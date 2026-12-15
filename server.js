// کلاس مجازی نیایش دو — single-file Node.js server (Express + ws)
// In-memory state: suitable for one school's live classes on a free Render web service.
// Note: free Render instances sleep when idle and state resets on restart — classes are live sessions.
const express = require('express');
const http = require('http');
const crypto = require('crypto');
const multer = require('multer');
const { WebSocketServer } = require('ws');
const path = require('path');

const PORT = process.env.PORT || 3000;
const MAX_PARTICIPANTS = 60;
const MAX_FILE_BYTES = 10 * 1024 * 1024; // 10 MB
const MAX_BOARD_OPS_PER_PAGE = 6000;
const MAX_CHAT = 500;

const app = express();
app.use(express.json({ limit: '256kb' }));
app.use(express.static(path.join(__dirname, 'public')));
// Shareable student join link: /class/123456 (contains ONLY the class code, never teacher token/PIN)
app.get('/class/:code', (_req, res) => res.sendFile(path.join(__dirname, 'public', 'index.html')));

const upload = multer({ storage: multer.memoryStorage(), limits: { fileSize: MAX_FILE_BYTES, files: 1 } });

/** code -> class object */
const classes = new Map();
// Master teacher password protects the admin view (list of grade links + teacher PINs).
// CHANGE IT on Render: set env MASTER_TEACHER_PASSWORD. Default below is only for first setup.
const MASTER_PASSWORD = process.env.MASTER_TEACHER_PASSWORD || process.env.TEACHER_CREATE_PASSWORD || 'niayesh2-teacher';
const GRADES = [
  ['grade1','کلاس اول'],['grade2','کلاس دوم'],['grade3','کلاس سوم'],
  ['grade4','کلاس چهارم'],['grade5','کلاس پنجم'],['grade6','کلاس ششم'],
];
// Teacher PIN per grade is derived from the master password, so it is permanent
// across restarts (and changes if the master password changes). Only its hash is stored on the class.
function derivePin(slug){
  const h = crypto.createHmac('sha256', MASTER_PASSWORD).update('pin:'+slug).digest();
  return String(100000 + (h.readUInt32BE(0) % 900000));
}

const uid = () => crypto.randomBytes(9).toString('hex');
const token = () => crypto.randomBytes(24).toString('hex');
const hash = v => crypto.createHash('sha256').update(String(v)).digest('hex');
const safeEq = (a,b)=>{ const x=Buffer.from(a),y=Buffer.from(b); return x.length===y.length && crypto.timingSafeEqual(x,y); };
// simple per-IP rate limit (anti code-enumeration)
const rl = new Map();
function rateLimited(ip, bucket, max, windowMs){
  const key=bucket+':'+ip, t=now();
  const arr=(rl.get(key)||[]).filter(x=>t-x<windowMs);
  arr.push(t); rl.set(key,arr);
  return arr.length>max;
}
const now = () => Date.now();
const clean = (s, max) => String(s == null ? '' : s).trim().slice(0, max);
// Accept Persian (۰-۹) and Arabic-Indic (٠-٩) digits typed on phone keyboards.
const normalizeSecret = v => String(v == null ? '' : v).trim()
  .replace(/[۰-۹]/g, d => String('۰۱۲۳۴۵۶۷۸۹'.indexOf(d)))
  .replace(/[٠-٩]/g, d => String('٠١٢٣٤٥٦٧٨٩'.indexOf(d)));
const secretEq = (input, expected) => safeEq(hash(normalizeSecret(input)), hash(normalizeSecret(expected)));

function newCode() {
  for (let i = 0; i < 200; i++) {
    const c = String(Math.floor(100000 + Math.random() * 900000));
    if (!classes.has(c)) return c;
  }
  throw new Error('no code available');
}

function makeParticipant(name, role) {
  return {
    id: uid(), name, role, tokenHash: null,
    joinedAt: now(), lastJoinAt: now(), leftAt: null,
    connected: false, hand: false,
    micAllowed: role === 'teacher', micOn: false, camOn: false, avJoined: false,
    kicked: false, totalMs: 0, sessionStart: null, ws: null,
  };
}

function publicParticipant(p) {
  return {
    id: p.id, name: p.name, role: p.role, connected: p.connected,
    hand: p.hand, micAllowed: p.micAllowed, micOn: p.micOn, camOn: p.camOn,
    avJoined: p.avJoined, joinedAt: p.joinedAt, kicked: p.kicked,
    durationMs: p.totalMs + (p.sessionStart ? now() - p.sessionStart : 0),
  };
}

function snapshot(cls) {
  return {
    code: cls.code, title: cls.title, teacherName: cls.teacherName,
    ended: cls.ended, teacherAway: cls.teacherAway, createdAt: cls.createdAt, sessionActive: !!cls.sessionActive,
    settings: { entryLocked: cls.entryLocked, chatLocked: cls.chatLocked, boardLocked: cls.boardLocked },
    presenterId: cls.presenterId, presentedFileId: cls.presentedFileId,
    schedule: cls.schedule, entryOpen: !!cls.entryOpen, serverNow: now(),
    participants: [...cls.participants.values()].map(publicParticipant),
    board: { pages: cls.boardPages, currentPage: cls.currentPage },
    chat: cls.chat.slice(-200),
    files: cls.files.map(f => ({ id: f.id, name: f.name, size: f.size, by: f.by, at: f.at })),
    poll: cls.poll ? {
      id: cls.poll.id, question: cls.poll.question, options: cls.poll.options,
      open: cls.poll.open, votes: cls.poll.votes,
      counts: cls.poll.options.map((_, i) => Object.values(cls.poll.votes).filter(v => v === i).length),
    } : null,
  };
}

function broadcast(cls, msg, exceptId) {
  const data = JSON.stringify(msg);
  for (const p of cls.participants.values()) {
    if (p.id === exceptId) continue;
    if (p.ws && p.ws.readyState === 1) { try { p.ws.send(data); } catch (_) {} }
  }
}
const broadcastPresence = cls => broadcast(cls, { type: 'presence', participants: [...cls.participants.values()].map(publicParticipant), teacherAway: cls.teacherAway, ended: cls.ended });

function auth(req, cls) {
  const t = req.headers['x-token'] || req.query.token || '';
  if (!t) return null;
  const h = hash(t);
  for (const p of cls.participants.values()) if (p.tokenHash && safeEq(p.tokenHash, h)) return p;
  return null;
}
function issueToken(p){ const raw=token(); p.tokenHash=hash(raw); return raw; }
function getClass(req, res) {
  const cls = classes.get(String(req.params.code || ''));
  if (!cls) { res.status(404).json({ error: 'کلاسی با این کد پیدا نشد.' }); return null; }
  return cls;
}

// ---------- HTTP API ----------
app.get('/healthz', (_req, res) => res.json({ ok: true, classes: classes.size }));

// Public list of fixed grade classes (no PINs, no tokens).
app.get('/api/grades', (_req, res) => {
  res.json({ grades: GRADES.map(([slug,label]) => {
    const cls = classes.get(slug);
    return { slug, label, title: cls ? cls.title : label, sessionActive: !!(cls && cls.sessionActive),
      entryOpen: !!(cls && cls.entryOpen), schedule: cls ? cls.schedule : {startAt:null,endAt:null},
      serverNow: now(), studentLink: '/class/' + slug };
  })});
});

// Admin/teacher view: protected by master password; shows each grade's student link + teacher PIN.
app.post('/api/admin', (req, res) => {
  if (rateLimited(req.ip, 'admin', 15, 10*60e3)) return res.status(429).json({ error: 'تلاش بیش از حد؛ کمی صبر کنید.' });
  const pw = (req.body && req.body.password) || '';
  if (!secretEq(pw, MASTER_PASSWORD)) return res.status(401).json({ error: 'رمز مدیریت درست نیست.' });
  res.json({ grades: GRADES.map(([slug,label]) => {
    const cls = classes.get(slug);
    return { slug, label, title: cls.title, sessionActive: !!cls.sessionActive,
      studentLink: '/class/' + slug, teacherPin: derivePin(slug),
      participants: [...cls.participants.values()].filter(p=>p.connected).length };
  })});
});

app.post('/api/classes', (req, res) => {
  if (rateLimited(req.ip, 'create', 30, 3600e3)) return res.status(429).json({ error: 'تلاش بیش از حد؛ کمی صبر کنید.' });
  // Teacher-only class creation: if the school sets TEACHER_CREATE_PASSWORD (Render env),
  // only someone who knows it (teachers) can create a class. Students can only join.
  if (!secretEq((req.body && req.body.createPassword) || '', MASTER_PASSWORD))
    return res.status(401).json({ error: 'ساخت کلاس جدید فقط با رمز مدیریت ممکن است؛ کلاس‌های اول تا ششم از قبل ساخته شده‌اند.' });
  const title = clean(req.body && req.body.title, 80) || 'کلاس مجازی';
  const teacherName = clean(req.body && req.body.teacherName, 60);
  if (!teacherName) return res.status(400).json({ error: 'نام معلم را وارد کنید.' });
  const code = newCode();
  const teacher = makeParticipant(teacherName, 'teacher');
  const teacherRaw = issueToken(teacher);
  const teacherPin = String(Math.floor(100000 + Math.random() * 900000));
  const cls = {
    code, title, teacherName, createdAt: now(), ended: false, teacherAway: false,
    teacherPinHash: hash(teacherPin),
    entryLocked: false, chatLocked: false, boardLocked: true, sessionActive: true,
    schedule: { startAt: null, endAt: null }, entryOpen: true,
    presenterId: null, presentedFileId: null,
    participants: new Map([[teacher.id, teacher]]),
    boardPages: [[]], currentPage: 0, chat: [], files: [], poll: null,
  };
  classes.set(code, cls);
  // teacherPin is shown ONCE to the creator; only its hash is stored.
  res.json({ code, token: teacherRaw, teacherPin, participantId: teacher.id, role: 'teacher' });
});

app.post('/api/classes/:code/join', (req, res) => {
  if (rateLimited(req.ip, 'join', 30, 10*60e3)) return res.status(429).json({ error: 'تلاش بیش از حد؛ کمی صبر کنید.' });
  const cls = getClass(req, res); if (!cls) return;
  if (cls.ended) return res.status(410).json({ error: 'این جلسه پایان یافته است.' });
  if (cls.entryLocked) return res.status(403).json({ error: 'ورود به کلاس توسط معلم قفل شده است.' });
  if (!cls.sessionActive || !cls.entryOpen) return res.status(403).json({ error: 'کلاس هنوز شروع نشده است؛ منتظر معلم باش و کمی بعد دوباره تلاش کن.' });
  if (cls.schedule && cls.schedule.endAt && now() > cls.schedule.endAt) return res.status(403).json({ error: 'زمان این کلاس تمام شده است.' });
  const name = clean(req.body && req.body.name, 60);
  if (!name) return res.status(400).json({ error: 'نام و نام خانوادگی را وارد کنید.' });
  const active = [...cls.participants.values()].filter(p => !p.kicked).length;
  if (active >= MAX_PARTICIPANTS) return res.status(403).json({ error: 'ظرفیت کلاس پر است.' });
  const student = makeParticipant(name, 'student');
  const raw = issueToken(student);
  cls.participants.set(student.id, student);
  broadcastPresence(cls);
  res.json({ code: cls.code, token: raw, participantId: student.id, role: 'student', title: cls.title, teacherName: cls.teacherName });
});

// Teacher entry: per-grade PIN or the master teacher password (either works for any grade).
app.post('/api/classes/:code/teacher-join', (req, res) => {
  if (rateLimited(req.ip, 'tjoin', 15, 10*60e3)) return res.status(429).json({ error: 'تلاش بیش از حد؛ کمی صبر کنید.' });
  const cls = getClass(req, res); if (!cls) return;
  const supplied = normalizeSecret((req.body && (req.body.password ?? req.body.pin)) || '').slice(0, 128);
  const pinOk = supplied && safeEq(cls.teacherPinHash, hash(supplied));
  const masterOk = supplied && secretEq(supplied, MASTER_PASSWORD);
  if (!pinOk && !masterOk) return res.status(401).json({ error: 'رمز معلم درست نیست؛ کلاس را انتخاب کن و رمز را دوباره با دقت وارد کن.' });
  const name = clean(req.body && req.body.name, 60) || cls.teacherName;
  if (!cls.sessionActive) { // teacher opening the class starts a fresh session
    cls.sessionActive = true; cls.ended = false; cls.teacherAway = false;
    cls.participants = new Map(); cls.boardPages = [[]]; cls.currentPage = 0;
    cls.chat = []; cls.files = []; cls.poll = null; cls.presenterId = null; cls.presentedFileId = null;
    cls.entryLocked = false; cls.chatLocked = false; cls.boardLocked = true;
    cls.entryOpen = !(cls.schedule && cls.schedule.startAt && cls.schedule.startAt > now());
    cls.createdAt = now();
  }
  cls.teacherName = name;
  const teacher = makeParticipant(name, 'teacher');
  const raw = issueToken(teacher);
  cls.participants.set(teacher.id, teacher);
  broadcastPresence(cls);
  res.json({ code: cls.code, token: raw, participantId: teacher.id, role: 'teacher', title: cls.title });
});

app.get('/api/classes/:code/state', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error: 'دسترسی ندارید.' });
  res.json({ ...snapshot(cls), me: { id: me.id, role: me.role, name: me.name } });
});

app.post('/api/classes/:code/files', upload.single('file'), (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error: 'دسترسی ندارید.' });
  if (me.role !== 'teacher') return res.status(403).json({ error: 'فقط معلم می‌تواند فایل بگذارد.' });
  if (!req.file) return res.status(400).json({ error: 'فایلی انتخاب نشده است.' });
  const file = {
    id: uid(), name: clean(req.file.originalname, 120) || 'file',
    size: req.file.size, mime: req.file.mimetype || 'application/octet-stream',
    by: me.name, at: now(), buffer: req.file.buffer,
  };
  cls.files.push(file);
  if (cls.files.length > 50) cls.files.splice(0, cls.files.length - 50);
  broadcast(cls, { type: 'files', files: snapshot(cls).files });
  res.json({ ok: true, file: { id: file.id, name: file.name, size: file.size } });
});

app.get('/api/classes/:code/files/:id', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error: 'دسترسی ندارید.' });
  const f = cls.files.find(x => x.id === req.params.id);
  if (!f) return res.status(404).json({ error: 'فایل پیدا نشد.' });
  res.setHeader('Content-Type', f.mime);
  res.setHeader('Content-Disposition', `attachment; filename*=UTF-8''${encodeURIComponent(f.name)}`);
  res.send(f.buffer);
});

const csvCell = v => `"${String(v == null ? '' : v).replace(/"/g, '""')}"`;
app.get('/api/classes/:code/attendance.csv', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.role !== 'teacher') return res.status(401).json({ error: 'فقط معلم می‌تواند گزارش بگیرد.' });
  const fmt = ts => ts ? new Date(ts).toLocaleString('fa-IR', { timeZone: 'Asia/Tehran' }) : '';
  const rows = [['نام', 'نقش', 'ساعت ورود', 'آخرین خروج', 'مدت حضور (دقیقه)', 'وضعیت']];
  for (const p of cls.participants.values()) {
    const dur = Math.round((p.totalMs + (p.sessionStart ? now() - p.sessionStart : 0)) / 60000);
    rows.push([p.name, p.role === 'teacher' ? 'معلم' : 'دانش‌آموز', fmt(p.joinedAt), fmt(p.leftAt), dur,
      p.kicked ? 'اخراج‌شده' : p.connected ? 'حاضر' : 'خارج‌شده']);
  }
  const csv = '﻿' + rows.map(r => r.map(csvCell).join(',')).join('\r\n');
  res.setHeader('Content-Type', 'text/csv; charset=utf-8');
  res.setHeader('Content-Disposition', `attachment; filename*=UTF-8''${encodeURIComponent('حضور و غیاب ' + cls.title + '.csv')}`);
  res.send(csv);
});

// ---------- WebSocket ----------
const server = http.createServer(app);
const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 512 * 1024 });

wss.on('connection', (ws, req) => {
  const url = new URL(req.url, 'http://x');
  const cls = classes.get(url.searchParams.get('code') || '');
  const t = url.searchParams.get('token') || '';
  let me = null;
  if (cls && t) { const h=hash(t); for (const p of cls.participants.values()) if (p.tokenHash && safeEq(p.tokenHash,h)) me = p; }
  if (!cls || !me || me.kicked) { try { ws.close(4001, 'unauthorized'); } catch (_) {} return; }

  if (me.ws && me.ws !== ws) { try { me.ws.close(4002, 'replaced'); } catch (_) {} }
  me.ws = ws; me.connected = true; me.lastJoinAt = now();
  if (!me.sessionStart) me.sessionStart = now();
  if (me.role === 'teacher') cls.teacherAway = false;
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });

  ws.send(JSON.stringify({ type: 'snapshot', state: snapshot(cls), me: { id: me.id, role: me.role, name: me.name } }));
  broadcastPresence(cls);

  const isTeacher = () => me.role === 'teacher';

  ws.on('message', raw => {
    let m; try { m = JSON.parse(raw.toString()); } catch (_) { return; }
    if (!m || typeof m.type !== 'string') return;
    if (cls.ended && !['signal'].includes(m.type)) return;

    switch (m.type) {
      case 'chat': {
        if (cls.chatLocked && !isTeacher()) { ws.send(JSON.stringify({type:'notice',text:'گفتگو توسط معلم بسته شده است.'})); return; }
        const text = clean(m.text, 1000); if (!text) return;
        const msg = { id: uid(), from: me.id, name: me.name, role: me.role, text, at: now() };
        cls.chat.push(msg); if (cls.chat.length > MAX_CHAT) cls.chat.splice(0, cls.chat.length - MAX_CHAT);
        broadcast(cls, { type: 'chat', msg });
        break;
      }
      case 'board-op': {
        if (cls.boardLocked && !isTeacher() && cls.presenterId !== me.id) return;
        const op = m.op; if (!op || typeof op !== 'object') return;
        const page = Math.min(Math.max(0, m.page | 0), cls.boardPages.length - 1);
        if (cls.boardPages[page].length >= MAX_BOARD_OPS_PER_PAGE) return;
        const safe = sanitizeOp(op, me.id); if (!safe) return;
        cls.boardPages[page].push(safe);
        broadcast(cls, { type: 'board-op', page, op: safe }, me.id);
        break;
      }
      case 'board-undo': {
        if (cls.boardLocked && !isTeacher() && cls.presenterId !== me.id) return;
        const page = Math.min(Math.max(0, m.page | 0), cls.boardPages.length - 1);
        const arr = cls.boardPages[page];
        for (let i = arr.length - 1; i >= 0; i--) {
          if (arr[i].by === me.id || isTeacher()) { arr.splice(i, 1); break; }
        }
        broadcast(cls, { type: 'board-sync', board: { pages: cls.boardPages, currentPage: cls.currentPage } });
        break;
      }
      case 'board-page': {
        if (!isTeacher()) return;
        let page = m.page | 0;
        if (m.add && cls.boardPages.length < 30) { cls.boardPages.push([]); page = cls.boardPages.length - 1; }
        cls.currentPage = Math.min(Math.max(0, page), cls.boardPages.length - 1);
        broadcast(cls, { type: 'board-page', currentPage: cls.currentPage, pageCount: cls.boardPages.length });
        break;
      }
      case 'board-clear': {
        if (!isTeacher()) return;
        const page = Math.min(Math.max(0, m.page | 0), cls.boardPages.length - 1);
        cls.boardPages[page] = [];
        broadcast(cls, { type: 'board-sync', board: { pages: cls.boardPages, currentPage: cls.currentPage } });
        break;
      }
      case 'hand': {
        me.hand = !!m.up;
        broadcastPresence(cls);
        if (me.hand) broadcast(cls, { type: 'hand-raised', id: me.id, name: me.name });
        break;
      }
      case 'allow-mic': {
        if (!isTeacher()) return;
        const target = cls.participants.get(m.id); if (!target) return;
        target.micAllowed = !!m.allow;
        if (!m.allow) target.micOn = false;
        if (m.allow) target.hand = false;
        broadcast(cls, { type: 'mic-permission', id: target.id, allow: target.micAllowed });
        broadcastPresence(cls);
        break;
      }
      case 'mute-all': {
        if (!isTeacher()) return;
        for (const p of cls.participants.values()) if (p.role === 'student') { p.micAllowed = false; p.micOn = false; }
        broadcast(cls, { type: 'mic-permission', id: 'all', allow: false });
        broadcastPresence(cls);
        break;
      }
      case 'kick': {
        if (!isTeacher()) return;
        const target = cls.participants.get(m.id); if (!target || target.role === 'teacher') return;
        target.kicked = true; target.connected = false;
        if (target.sessionStart) { target.totalMs += now() - target.sessionStart; target.sessionStart = null; }
        target.leftAt = now();
        if (target.ws) { try { target.ws.send(JSON.stringify({ type: 'kicked' })); target.ws.close(4003, 'kicked'); } catch (_) {} }
        broadcastPresence(cls);
        break;
      }
      case 'media-state': {
        me.micOn = !!m.micOn && (me.micAllowed || isTeacher());
        me.camOn = !!m.camOn;
        me.avJoined = !!m.avJoined;
        broadcastPresence(cls);
        break;
      }
      case 'av-join': {
        me.avJoined = true;
        broadcast(cls, { type: 'av-join', id: me.id }, me.id);
        broadcastPresence(cls);
        break;
      }
      case 'av-leave': {
        me.avJoined = false; me.micOn = false; me.camOn = false;
        broadcast(cls, { type: 'av-leave', id: me.id }, me.id);
        broadcastPresence(cls);
        break;
      }
      case 'signal': {
        const target = cls.participants.get(m.to);
        if (target && target.ws && target.ws.readyState === 1) {
          try { target.ws.send(JSON.stringify({ type: 'signal', from: me.id, data: m.data })); } catch (_) {}
        }
        break;
      }
      case 'poll-create': {
        if (!isTeacher()) return;
        const question = clean(m.question, 200);
        const options = (Array.isArray(m.options) ? m.options : []).map(o => clean(o, 80)).filter(Boolean).slice(0, 6);
        if (!question || options.length < 2) return;
        cls.poll = { id: uid(), question, options, open: true, votes: {} };
        broadcast(cls, { type: 'poll', poll: snapshot(cls).poll });
        break;
      }
      case 'poll-vote': {
        if (!cls.poll || !cls.poll.open) return;
        const idx = m.index | 0;
        if (idx < 0 || idx >= cls.poll.options.length) return;
        cls.poll.votes[me.id] = idx;
        broadcast(cls, { type: 'poll', poll: snapshot(cls).poll });
        break;
      }
      case 'poll-close': {
        if (!isTeacher() || !cls.poll) return;
        cls.poll.open = false;
        broadcast(cls, { type: 'poll', poll: snapshot(cls).poll });
        break;
      }
      case 'settings': { // teacher-only locks
        if (!isTeacher()) return;
        if (typeof m.entryLocked === 'boolean') cls.entryLocked = m.entryLocked;
        if (typeof m.chatLocked === 'boolean') cls.chatLocked = m.chatLocked;
        if (typeof m.boardLocked === 'boolean') cls.boardLocked = m.boardLocked;
        broadcast(cls, { type: 'settings', settings: { entryLocked: cls.entryLocked, chatLocked: cls.chatLocked, boardLocked: cls.boardLocked } });
        break;
      }
      case 'make-presenter': {
        if (!isTeacher()) return;
        const target = m.id ? cls.participants.get(m.id) : null;
        cls.presenterId = target ? target.id : null;
        broadcast(cls, { type: 'presenter', presenterId: cls.presenterId });
        broadcastPresence(cls);
        break;
      }
      case 'present-file': {
        if (!isTeacher()) return;
        const f = m.fileId ? cls.files.find(x => x.id === m.fileId) : null;
        cls.presentedFileId = f ? f.id : null;
        broadcast(cls, { type: 'present-file', fileId: cls.presentedFileId });
        break;
      }
      case 'set-schedule': {
        if (!isTeacher()) return;
        const startAt = Number(m.startAt) || null, endAt = Number(m.endAt) || null;
        cls.schedule = { startAt, endAt };
        if (startAt && startAt > now()) cls.entryOpen = false;
        if (startAt && startAt <= now()) cls.entryOpen = true;
        broadcast(cls, { type: 'schedule', schedule: cls.schedule, entryOpen: cls.entryOpen, serverNow: now() });
        break;
      }
      case 'start-now': { // teacher opens entry early / immediately
        if (!isTeacher()) return;
        cls.entryOpen = true; cls.sessionActive = true; cls.ended = false;
        if (!cls.schedule.startAt || cls.schedule.startAt > now()) cls.schedule.startAt = now();
        broadcast(cls, { type: 'schedule', schedule: cls.schedule, entryOpen: true, serverNow: now() });
        broadcast(cls, { type: 'notice', text: 'کلاس شروع شد؛ دانش‌آموزها می‌توانند وارد شوند.' });
        break;
      }
      case 'teacher-leave': { // temporary leave; class stays open
        if (!isTeacher()) return;
        cls.teacherAway = true;
        broadcastPresence(cls);
        broadcast(cls, { type: 'notice', text: 'معلم موقتاً از کلاس خارج شد؛ کلاس ادامه دارد.' });
        break;
      }
      case 'end-session': {
        if (!isTeacher()) return;
        cls.ended = true; cls.sessionActive = false; cls.entryOpen = false;
        if (cls.poll) cls.poll.open = false;
        for (const p of cls.participants.values()) {
          if (p.sessionStart) { p.totalMs += now() - p.sessionStart; p.sessionStart = null; }
          if (!p.leftAt) p.leftAt = now();
        }
        broadcast(cls, { type: 'ended' });
        broadcastPresence(cls);
        break;
      }
      case 'ping': ws.send(JSON.stringify({ type: 'pong' })); break;
    }
  });

  ws.on('close', () => {
    if (me.ws !== ws) return; // replaced by a newer connection
    me.ws = null; me.connected = false; me.avJoined = false; me.micOn = false; me.camOn = false;
    if (me.sessionStart) { me.totalMs += now() - me.sessionStart; me.sessionStart = null; }
    me.leftAt = now();
    if (me.role === 'teacher' && !cls.ended) cls.teacherAway = true;
    broadcast(cls, { type: 'av-leave', id: me.id });
    broadcastPresence(cls);
  });
});

function sanitizeOp(op, by) {
  const num = v => (typeof v === 'number' && isFinite(v)) ? Math.min(1.2, Math.max(-0.2, v)) : null;
  const color = /^#[0-9a-fA-F]{6}$/.test(op.color || '') ? op.color : '#1f2937';
  const size = Math.min(60, Math.max(1, Number(op.size) || 4));
  if (op.kind === 'stroke' && Array.isArray(op.points)) {
    const points = op.points.slice(0, 2000).map(p => [num(p[0]), num(p[1])]).filter(p => p[0] !== null && p[1] !== null);
    if (points.length < 1) return null;
    return { id: uid(), kind: 'stroke', tool: op.tool === 'eraser' ? 'eraser' : 'pen', points, color, size, by };
  }
  if (op.kind === 'shape' && ['line', 'rect', 'circle'].includes(op.shape)) {
    const x1 = num(op.x1), y1 = num(op.y1), x2 = num(op.x2), y2 = num(op.y2);
    if ([x1, y1, x2, y2].includes(null)) return null;
    return { id: uid(), kind: 'shape', shape: op.shape, x1, y1, x2, y2, color, size, by };
  }
  if (op.kind === 'text') {
    const x = num(op.x), y = num(op.y), text = clean(op.text, 120);
    if (x === null || y === null || !text) return null;
    return { id: uid(), kind: 'text', x, y, text, color, size: Math.min(72, Math.max(12, Number(op.size) || 24)), by };
  }
  return null;
}

function seedGradeClasses(){
  for (const [slug,label] of GRADES){
    if (classes.has(slug)) continue;
    classes.set(slug, {
      code: slug, title: label + ' — نیایش دو', teacherName: 'معلم ' + label,
      createdAt: now(), ended: false, teacherAway: false, sessionActive: false,
      teacherPinHash: hash(derivePin(slug)),
      entryLocked: false, chatLocked: false, boardLocked: true,
      schedule: { startAt: null, endAt: null }, entryOpen: false,
      presenterId: null, presentedFileId: null,
      participants: new Map(), boardPages: [[]], currentPage: 0, chat: [], files: [], poll: null,
    });
  }
}
seedGradeClasses();

// heartbeat + cleanup of old classes
setInterval(() => {
  for (const ws of wss.clients) {
    if (ws.isAlive === false) { try { ws.terminate(); } catch (_) {} continue; }
    ws.isAlive = false; try { ws.ping(); } catch (_) {}
  }
  for (const cls of classes.values()){
    if (cls.sessionActive && !cls.entryOpen && cls.schedule && cls.schedule.startAt && now() >= cls.schedule.startAt){
      cls.entryOpen = true;
      broadcast(cls, { type: 'schedule', schedule: cls.schedule, entryOpen: true, serverNow: now() });
    }
    if (cls.sessionActive && cls.schedule && cls.schedule.endAt && now() > cls.schedule.endAt){
      cls.ended = true; cls.sessionActive = false; cls.entryOpen = false;
      if (cls.poll) cls.poll.open = false;
      broadcast(cls, { type: 'ended' }); broadcastPresence(cls);
    }
  }
  const cutoff = now() - 24 * 3600 * 1000;
  for (const [code, cls] of classes) if (!GRADES.some(g=>g[0]===code) && cls.createdAt < cutoff) classes.delete(code);
}, 5000).unref();

server.listen(PORT, () => console.log(`Niayesh2 classroom listening on :${PORT}`));
