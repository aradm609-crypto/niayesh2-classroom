// کلاس مجازی نیایش دو — single-file Node.js server (Express + ws)
// In-memory state: suitable for one school's live classes on a free Render web service.
// Note: free Render instances sleep when idle and state resets on restart — classes are live sessions.
const express = require('express');
const http = require('http');
const crypto = require('crypto');
const multer = require('multer');
const { WebSocketServer } = require('ws');
const path = require('path');
const net = require('net');

const PORT = process.env.PORT || 3000;
const MAX_PARTICIPANTS = 60;
const MAX_FILE_BYTES = 20 * 1024 * 1024; // 20 MB per file (frontend, backend and in-memory storage agree)
const MAX_BOOK_BYTES = 100 * 1024 * 1024; // 100 MB per PDF book (frontend/backend/storage agree)
const MAX_BOOK_TOTAL_BYTES = 200 * 1024 * 1024; // global in-memory guard: Render free has ~512MB RAM total
const MAX_BOARD_OPS_PER_PAGE = 6000;
const MAX_CHAT = 500;

const app = express();
// Do not derive security decisions from Express/X-Forwarded-For parsing (see clientIp).
app.set('trust proxy', false);
app.use((_req,res,next)=>{ res.setHeader('X-Content-Type-Options','nosniff');
  res.setHeader('Content-Security-Policy',
    "default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; " +
    "img-src 'self' data: blob:; media-src 'self' blob:; connect-src 'self' ws: wss:; " +
    "font-src 'self' data:; frame-src 'self' blob:; object-src 'none'; base-uri 'self'; " +
    "form-action 'self'; frame-ancestors 'self'");
  res.setHeader('X-Frame-Options','SAMEORIGIN');
  res.setHeader('Strict-Transport-Security','max-age=31536000; includeSubDomains');
  res.setHeader('Referrer-Policy','same-origin'); next(); });
app.use(express.json({ limit: '256kb' }));
app.use((err,_req,res,next)=>{ if(err && (err.type==='entity.parse.failed'||err.type==='entity.too.large'))
  return res.status(400).json({ error:'درخواست درست فرستاده نشد؛ دوباره تلاش کن.' }); next(err); });
app.use(express.static(path.join(__dirname, 'public'), {
  setHeaders(res, filePath){ if (filePath.endsWith('.html')) res.setHeader('Cache-Control','no-store, no-cache, must-revalidate'); },
}));
// Shareable student join link: /class/123456 (contains ONLY the class code, never teacher token/PIN)
app.get('/class/:code', (_req, res) => res.sendFile(path.join(__dirname, 'public', 'index.html')));

const upload = multer({ storage: multer.memoryStorage(), limits: { fileSize: MAX_FILE_BYTES + 1, files: 1 } }); // +1 so exactly 20MB passes; checked below

/** code -> class object */
const classes = new Map();
// Master teacher password protects the admin view (list of grade links + teacher PINs).
// Set env MASTER_TEACHER_PASSWORD on Render. No default: unset means fail-closed.
const MASTER_PASSWORD = process.env.MASTER_TEACHER_PASSWORD || process.env.TEACHER_CREATE_PASSWORD || null;
if (!MASTER_PASSWORD) console.warn('MASTER_TEACHER_PASSWORD is not set: admin and master teacher login are disabled (fail-closed).');
// Ephemeral secret so grade PINs are unguessable when no master password is configured.
const PIN_SECRET = MASTER_PASSWORD || crypto.randomBytes(32).toString('hex');
const GRADES = [
  ['grade1','کلاس اول'],['grade2','کلاس دوم'],['grade3','کلاس سوم'],
  ['grade4','کلاس چهارم'],['grade5','کلاس پنجم'],['grade6','کلاس ششم'],
];
// Teacher PIN per grade is derived from the master password, so it is permanent
// across restarts (and changes if the master password changes). Only its hash is stored on the class.
function derivePin(slug){
  const h = crypto.createHmac('sha256', PIN_SECRET).update('pin:'+slug).digest();
  return String(100000 + (h.readUInt32BE(0) % 900000));
}

const uid = () => crypto.randomBytes(9).toString('hex');
const token = () => crypto.randomBytes(24).toString('hex');
const hash = v => crypto.createHash('sha256').update(String(v)).digest('hex');
const safeEq = (a,b)=>{ const x=Buffer.from(String(a == null ? '' : a)), y=Buffer.from(String(b == null ? '' : b));
  // Always run timingSafeEqual on equal-length digests, even for different-length inputs.
  const xd=crypto.createHash('sha256').update(x).digest(), yd=crypto.createHash('sha256').update(y).digest();
  return x.length===y.length && crypto.timingSafeEqual(xd,yd); };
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
const secretEq = (input, expected) => { const ok=safeEq(hash(normalizeSecret(input)), hash(normalizeSecret(expected || ''))); return !!expected && ok; };
// Password-route lockout, with SEPARATE counters per credential channel
// (master vs grade PIN) so success with one never resets guesses against the other:
//  - per scope+IP: 5 failures lock that channel for that IP for 15 minutes;
//  - global per scope: a high failure ceiling in 15 minutes locks that scope, so
//    rotating IPs cannot bypass guessing limits. The master scope is SHARED by
//    admin, class creation and teacher-join for every class.
// Client IP: Render public traffic passes Cloudflare, which sets CF-Connecting-IP and
// rejects a client-supplied CF-Connecting-IP (403/error 1000, verified live). We only
// trust it on Render (RENDER=true, set by Render) with a CF-Ray present; X-Forwarded-For
// is never read (Render appends to a client-supplied value, so it is forgeable).
// Off Render we use the socket address only. Residual risk: a caller already inside
// Render's private network could forge CF headers; internet callers cannot.
const normalizeIp = v => String(v || '').trim().replace(/^::ffff:/i,'');
function clientIp(req){
  const cfIp = normalizeIp(req.headers && req.headers['cf-connecting-ip']);
  const cfRay = String((req.headers && req.headers['cf-ray']) || '');
  if (process.env.RENDER === 'true' && net.isIP(cfIp) && /^[0-9a-f]+-[A-Z]{3}$/i.test(cfRay)) return cfIp;
  return normalizeIp(req.socket && req.socket.remoteAddress) || 'unknown';
}
const AUTH_MAX_FAILS = 5, AUTH_LOCK_MS = 15 * 60 * 1000;
const AUTH_GLOBAL_MAX_FAILS = 60; // per credential channel per 15 min, across all IPs
const authFails = new Map(); // scope|ip -> {n, until, lastAt}
const authGlobalFails = new Map(); // scope -> {times:[], until}
const authLockKey = (scope, req) => scope + '|' + clientIp(req);
function authLocked(scope, req){
  const f = authFails.get(authLockKey(scope, req));
  if (f && f.until && f.until > now()) return true;
  if (f && f.until && f.until <= now()) authFails.delete(authLockKey(scope, req));
  const g = authGlobalFails.get(scope);
  return !!(g && g.until && g.until > now());
}
function recordAuthFail(scope, req){
  const key = authLockKey(scope, req);
  const f = authFails.get(key) || { n:0, until:0, lastAt:0 };
  f.n++; f.lastAt = now();
  if (f.n >= AUTH_MAX_FAILS) f.until = now() + AUTH_LOCK_MS;
  authFails.set(key, f);
  const g = authGlobalFails.get(scope) || { times:[], until:0 };
  g.times = g.times.filter(t => now() - t < AUTH_LOCK_MS);
  g.times.push(now());
  if (g.times.length >= AUTH_GLOBAL_MAX_FAILS) g.until = now() + AUTH_LOCK_MS;
  authGlobalFails.set(scope, g);
}
// Success clears ONLY that channel's per-IP counter (never the other channel,
// never the global ceiling).
const clearAuthFails = (scope, req) => authFails.delete(authLockKey(scope, req));
const authLockError = res => res.status(429).json({ error: 'رمز چند بار اشتباه وارد شد؛ ۱۵ دقیقه صبر کن و دوباره تلاش کن.' });
const normalizeName = v => clean(v,60).replace(/\s+/g,' ').replace(/ي/g,'ی').replace(/ك/g,'ک').toLowerCase();
const opPoints = op => op && op.kind==='stroke' && Array.isArray(op.points) ? op.points.length : 1;
function recountBoardPoints(cls){ cls.boardPoints = cls.boardPages.reduce((sum,pg)=>sum+pg.reduce((a,op)=>a+opPoints(op),0),0); return cls.boardPoints; }
const touch = cls => { if (cls) cls.lastActivityAt = now(); };

function newCode() {
  for (let i = 0; i < 200; i++) {
    const c = String(crypto.randomInt(100000, 1000000));
    if (!classes.has(c)) return c;
  }
  throw new Error('no code available');
}

function makeParticipant(name, role, deviceId) {
  return {
    id: uid(), name, role, tokenHash: null, tokenExpiresAt: null,
    joinedAt: now(), lastJoinAt: now(), leftAt: null,
    connected: false, hand: false,
    micAllowed: role === 'teacher', micOn: false, camOn: false, avJoined: false,
    kicked: false, totalMs: 0, sessionStart: null, ws: null, deviceId: clean(deviceId,80)||null,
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

const CHAT_MODES = ['public','teacher','closed'];
const chatModeOf = cls => CHAT_MODES.includes(cls.chatMode) ? cls.chatMode : (cls.chatLocked ? 'closed' : 'public');
const settingsOf = cls => ({ entryLocked: cls.entryLocked, chatMode: chatModeOf(cls),
  chatLocked: chatModeOf(cls) !== 'public', boardLocked: cls.boardLocked, boardOnly: !!cls.boardOnly });
function snapshot(cls, viewer) {
  // Board-only mode (voice is in Shad): students get a lightweight board-only
  // snapshot — no chat/files/poll payloads — for weak internet / phones.
  const boardOnlyStudent = !!cls.boardOnly && !(viewer && viewer.role === 'teacher');
  return {
    code: cls.code, title: cls.title, teacherName: cls.teacherName,
    ended: cls.ended, teacherAway: cls.teacherAway, createdAt: cls.createdAt, sessionActive: !!cls.sessionActive,
    settings: settingsOf(cls),
    presenterId: cls.presenterId, presentedFileId: cls.presentedFileId,
    presentedBookId: boardOnlyStudent ? null : (cls.presentedBookId||null), presentedPage: cls.presentedPage||1,
    annotations: boardOnlyStudent ? {} : (cls.annotations||{}),
    schedule: cls.schedule, entryOpen: !!cls.entryOpen, serverNow: now(),
    participants: boardOnlyStudent ? [...cls.participants.values()].map(p=>({id:p.id,name:p.name,role:p.role,connected:p.connected,hand:false,micAllowed:false,micOn:false,camOn:false,avJoined:false,joinedAt:p.joinedAt,kicked:p.kicked,durationMs:0})) : [...cls.participants.values()].map(publicParticipant),
    board: { pages: cls.boardPages.map((pg,i)=> i===cls.currentPage ? pg : null), currentPage: cls.currentPage },
    chat: boardOnlyStudent ? [] : cls.chat.filter(m=>!m.private || (viewer&&viewer.role==='teacher') || (viewer&&m.from===viewer.id)).slice(-50),
    pinnedChat: boardOnlyStudent ? null : (cls.pinnedChat || null),
    files: boardOnlyStudent ? [] : cls.files.map(f => ({ id: f.id, name: f.name, size: f.size, mime: f.mime, by: f.by, at: f.at })),
    books: boardOnlyStudent ? [] : (cls.books||[]).map(b => ({ id: b.id, name: b.name, size: b.size, by: b.by, at: b.at })),
    poll: boardOnlyStudent ? null : (cls.poll ? {
      id: cls.poll.id, question: cls.poll.question, options: cls.poll.options,
      open: cls.poll.open,
      votes: viewer && viewer.role==='teacher' ? cls.poll.votes
        : (viewer && cls.poll.votes[viewer.id]!==undefined ? { [viewer.id]: cls.poll.votes[viewer.id] } : {}),
      // Students must not see live counts while the poll is open (herding); teacher always sees,
      // everyone sees after close. Zeros (not real counts) are sent to students while open.
      countsHidden: !!(cls.poll.open && !(viewer && viewer.role==='teacher')),
      counts: (cls.poll.open && !(viewer && viewer.role==='teacher'))
        ? cls.poll.options.map(() => 0)
        : cls.poll.options.map((_, i) => Object.values(cls.poll.votes).filter(v => v === i).length),
    } : null),
  };
}

function broadcast(cls, msg, exceptId) {
  const data = JSON.stringify(msg);
  for (const p of cls.participants.values()) {
    if (p.id === exceptId) continue;
    if (p.ws && p.ws.readyState === 1) { try { p.ws.send(data); } catch (_) {} }
  }
}
function broadcastPoll(cls){ for(const p of cls.participants.values()) if(p.ws&&p.ws.readyState===1){ try{p.ws.send(JSON.stringify({type:'poll',poll:snapshot(cls,p).poll}));}catch(_){} } }
const broadcastPresence = cls => broadcast(cls, { type: 'presence', participants: [...cls.participants.values()].map(publicParticipant), teacherAway: cls.teacherAway, ended: cls.ended });

const TEACHER_TOKEN_TTL_MS = 12 * 60 * 60 * 1000; // teacher session token: random, 12h expiry
const tokenExpired = p => !!(p && p.tokenExpiresAt && p.tokenExpiresAt <= now());
const revokeToken = p => { p.tokenHash = null; p.tokenExpiresAt = null; };
function auth(req, cls) {
  const t = req.headers['x-token'] || ''; // header only: tokens never travel in URLs/logs
  if (!t) return null;
  const h = hash(t);
  for (const p of cls.participants.values()) if (p.tokenHash && safeEq(p.tokenHash, h)) {
    if (tokenExpired(p)) { revokeToken(p); return null; }
    return p;
  }
  return null;
}
function issueToken(p, ttlMs){ const raw=token(); p.tokenHash=hash(raw);
  p.tokenExpiresAt = ttlMs ? now() + ttlMs : null; return raw; }
function getClass(req, res) {
  const cls = classes.get(String(req.params.code || ''));
  if (!cls) { res.status(404).json({ error: 'کلاسی با این کد پیدا نشد.' }); return null; }
  return cls;
}

const csvCell = v => { let t=String(v==null?'':v); if(/^[=+\-@\t\r]/.test(t)) t="'"+t; return '"'+t.replace(/"/g,'""')+'"'; };
function attendanceCsv(cls){
  const fmt = ts => ts ? new Date(ts).toLocaleString('fa-IR', { timeZone: 'Asia/Tehran' }) : '';
  const rows = [['نام','نقش','ساعت ورود','آخرین خروج','مدت حضور (دقیقه)','وضعیت']];
  for (const p of cls.participants.values()) {
    const dur = Math.round((p.totalMs + (p.sessionStart ? now()-p.sessionStart : 0))/60000);
    rows.push([p.name, p.role==='teacher'?'معلم':'دانش‌آموز', fmt(p.joinedAt), fmt(p.leftAt), dur,
      p.kicked?'اخراج‌شده':p.connected?'حاضر':'خارج‌شده']);
  }
  return '\ufeff' + rows.map(r=>r.map(csvCell).join(',')).join('\r\n');
}
function archiveAttendance(cls){
  cls.lastAttendanceCsv = attendanceCsv(cls);
  cls.lastAttendanceId = cls.sessionSeq || 1;
}
function endSession(cls){
  // Archive attendance BEFORE closing/invalidating session tokens. The report stays
  // downloadable for 30 minutes via reportGrant with the old teacher token only.
  for (const p of cls.participants.values()) {
    if (p.sessionStart) { p.totalMs += now()-p.sessionStart; p.sessionStart=null; }
    if (!p.leftAt) p.leftAt = now();
  }
  archiveAttendance(cls);
  // Read-only grant: the old teacher token can fetch this one report for 30 minutes, nothing else.
  const endingTeacher = [...cls.participants.values()]
    .find(p => p.role === 'teacher' && p.tokenHash && !tokenExpired(p));
  cls.reportGrant = endingTeacher
    ? { hash: endingTeacher.tokenHash, exp: now() + 30 * 60e3, csv: cls.lastAttendanceCsv }
    : null;
  cls.ended=true; cls.sessionActive=false; cls.entryOpen=false;
  if (cls.poll) cls.poll.open=false;
  broadcast(cls,{type:'ended'}); broadcastPresence(cls);
  for (const p of cls.participants.values()) {
    revokeToken(p); p.connected=false; p.avJoined=false; p.micOn=false; p.camOn=false;
    if (p.ws) { const ws=p.ws; p.ws=null; try{ws.close(4004,'ended');}catch(_){} }
  }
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
  if (authLocked('master', req)) return authLockError(res);
  const pw = (req.body && req.body.password) || '';
  if (!secretEq(pw, MASTER_PASSWORD)) { recordAuthFail('master', req);
    return res.status(401).json({ error: 'رمز مدیریت درست نیست.' }); }
  clearAuthFails('master', req);
  res.json({ grades: GRADES.map(([slug,label]) => {
    const cls = classes.get(slug);
    return { slug, label, title: cls.title, sessionActive: !!cls.sessionActive,
      studentLink: '/class/' + slug, teacherPin: derivePin(slug),
      participants: [...cls.participants.values()].filter(p=>p.connected).length };
  })});
});

app.post('/api/classes', (req, res) => {
  if (authLocked('master', req)) return authLockError(res);
  // Teacher-only class creation: only someone who knows MASTER_PASSWORD
  // (MASTER_TEACHER_PASSWORD env) can create a class. Students can only join.
  if (!secretEq((req.body && req.body.createPassword) || '', MASTER_PASSWORD)) { recordAuthFail('master', req);
    return res.status(401).json({ error: 'ساخت کلاس جدید فقط با رمز مدیریت ممکن است؛ کلاس‌های اول تا ششم از قبل ساخته شده‌اند.' }); }
  clearAuthFails('master', req);
  const title = clean(req.body && req.body.title, 80) || 'کلاس مجازی';
  const teacherName = clean(req.body && req.body.teacherName, 60);
  if (!teacherName) return res.status(400).json({ error: 'نام معلم را وارد کنید.' });
  const code = newCode();
  const teacher = makeParticipant(teacherName, 'teacher');
  const teacherRaw = issueToken(teacher, TEACHER_TOKEN_TTL_MS);
  const teacherPin = String(crypto.randomInt(100000, 1000000));
  const cls = {
    code, title, teacherName, createdAt: now(), lastActivityAt: now(), ended: false, teacherAway: false,
    teacherPinHash: hash(teacherPin),
    entryLocked: false, chatLocked: false, chatMode: 'public', boardLocked: true, boardOnly: false, sessionActive: true,
    schedule: { startAt: null, endAt: null }, entryOpen: true,
    presenterId: null, presentedFileId: null, presentedBookId: null, presentedPage: 1, annotations: {},
    participants: new Map([[teacher.id, teacher]]), bannedNames:new Set(), bannedDevices:new Set(), boardPoints:0, lastAttendanceCsv:null, lastAttendanceId:null, sessionSeq:1,
    boardPages: [[]], currentPage: 0, chat: [], pinnedChat: null, files: [], poll: null,
  };
  classes.set(code, cls);
  // teacherPin is shown ONCE to the creator; only its hash is stored.
  res.json({ code, token: teacherRaw, teacherPin, participantId: teacher.id, role: 'teacher' });
});

app.post('/api/classes/:code/join', (req, res) => {
  // Generous per-IP limit (whole school may share one NAT IP), stricter per device.
  if (rateLimited(clientIp(req), 'join', 300, 10*60e3)) return res.status(429).json({ error: 'تلاش بیش از حد؛ کمی صبر کنید.' });
  const joinDeviceId = clean(req.body && req.body.deviceId, 80) || null;
  if (joinDeviceId && rateLimited(joinDeviceId, 'join-device', 20, 10*60e3))
    return res.status(429).json({ error: 'تلاش بیش از حد از این دستگاه؛ کمی صبر کنید.' });
  const cls = getClass(req, res); if (!cls) return;
  if (cls.ended) return res.status(410).json({ error: 'این جلسه پایان یافته است.' });
  if (cls.entryLocked) return res.status(403).json({ error: 'ورود به کلاس توسط معلم قفل شده است.' });
  if (!cls.sessionActive || !cls.entryOpen) return res.status(403).json({ error: 'کلاس هنوز شروع نشده است؛ منتظر معلم باش و کمی بعد دوباره تلاش کن.' });
  if (cls.schedule && cls.schedule.endAt && now() > cls.schedule.endAt) return res.status(403).json({ error: 'زمان این کلاس تمام شده است.' });
  const name = clean(req.body && req.body.name, 60).replace(/\s+/g,' ');
  if (name.split(' ').filter(w=>w.length>=2).length < 2)
    return res.status(400).json({ error: 'لطفاً نام و نام خانوادگی کاملت را بنویس؛ مثلاً «سارا محمدی».' });
  const deviceId = joinDeviceId;
  if ((cls.bannedNames && cls.bannedNames.has(normalizeName(name))) ||
      (deviceId && cls.bannedDevices && cls.bannedDevices.has(deviceId)))
    return res.status(403).json({ error: 'ورود شما به این جلسه توسط معلم بسته شده است.' });
  // Rejoin: same normalized name in same session reuses the record (attendance preserved).
  let student = [...cls.participants.values()].find(p=>p.role==='student'&&!p.kicked&&normalizeName(p.name)===normalizeName(name));
  // Same name already connected from a DIFFERENT device: refuse (likely a namesake/impostor).
  if (student && student.connected && deviceId && student.deviceId && student.deviceId !== deviceId)
    return res.status(409).json({ error: 'دانش‌آموزی با همین نام از دستگاه دیگری داخل کلاس است؛ اگر خودت هستی کمی صبر کن یا به معلم بگو.' });
  if (!student) {
    const active = [...cls.participants.values()].filter(p => !p.kicked && p.connected).length;
    if (active >= MAX_PARTICIPANTS) return res.status(403).json({ error: 'ظرفیت کلاس پر است.' });
    if (cls.participants.size >= 300) return res.status(403).json({ error: 'ظرفیت فهرست کلاس پر است؛ به معلم بگو جلسه را تازه شروع کند.' });
    student = makeParticipant(name, 'student', deviceId);
    cls.participants.set(student.id, student);
  } else {
    student.lastJoinAt = now(); student.leftAt = null; if (deviceId) student.deviceId = deviceId;
    if (student.ws) { try{student.ws.close(4002,'replaced');}catch(_){} student.ws=null; student.connected=false; }
  }
  touch(cls);
  const raw = issueToken(student);
  broadcastPresence(cls);
  res.json({ code: cls.code, token: raw, participantId: student.id, role: 'student', title: cls.title, teacherName: cls.teacherName });
});

// Teacher entry: per-grade PIN or the master teacher password (either works for any grade).
app.post('/api/classes/:code/teacher-join', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const pinScope = 'teacher:' + cls.code + ':pin';
  const masterScope = 'master'; // shared: admin + create + teacher-join, all classes
  // Lock is checked BEFORE any password comparison, so a locked IP gets the
  // identical 429 whether the supplied password is correct or wrong (no oracle).
  // If either channel is locked for this IP, the whole teacher-join is rejected.
  if (authLocked(pinScope, req) || authLocked(masterScope, req)) return authLockError(res);
  const supplied = normalizeSecret((req.body && (req.body.password ?? req.body.pin)) || '').slice(0, 128);
  const pinOk = !!supplied && safeEq(cls.teacherPinHash, hash(supplied));
  const masterOk = !!supplied && secretEq(supplied, MASTER_PASSWORD);
  if (pinOk) clearAuthFails(pinScope, req); // PIN success must NOT reset master guesses
  else if (masterOk) clearAuthFails(masterScope, req);
  else {
    // No channel inference from shape: every failure counts against BOTH the
    // class PIN counter and the shared master counter.
    recordAuthFail(pinScope, req);
    recordAuthFail(masterScope, req);
    return res.status(401).json({ error: 'رمز معلم درست نیست؛ کلاس را انتخاب کن و رمز را دوباره با دقت وارد کن.' });
  }
  const name = clean(req.body && req.body.name, 60) || cls.teacherName;
  if (!cls.sessionActive) { // teacher opening the class starts a fresh session
    if (cls.participants.size) archiveAttendance(cls); // archive before reset; reportGrant persists
    cls.sessionSeq = (cls.sessionSeq || 1) + 1;
    cls.sessionActive = true; cls.ended = false; cls.teacherAway = false;
    cls.bannedNames = new Set(); cls.bannedDevices = new Set(); cls.boardPoints = 0;
    cls.participants = new Map(); cls.boardPages = [[]]; cls.currentPage = 0;
    cls.chat = []; cls.pinnedChat = null; cls.files = []; cls.books = []; cls.poll = null; cls.presenterId = null; cls.presentedFileId = null; cls.presentedBookId = null; cls.presentedPage = 1; cls.annotations = {};
    cls.entryLocked = false; cls.chatLocked = false; cls.chatMode = 'public'; cls.boardLocked = true; cls.boardOnly = false;
    // A schedule left over from a previous day must not auto-end the fresh session:
    // drop a past end time (and a wholly past window); keep a future start time.
    if (cls.schedule && cls.schedule.endAt && cls.schedule.endAt <= now()) {
      cls.schedule = (cls.schedule.startAt && cls.schedule.startAt > now())
        ? { startAt: cls.schedule.startAt, endAt: null } : { startAt: null, endAt: null };
    }
    cls.entryOpen = !(cls.schedule && cls.schedule.startAt && cls.schedule.startAt > now());
    cls.createdAt = now();
  }
  cls.teacherName = name; touch(cls);
  // Single teacher record: rejoin reuses it (attendance preserved, no duplicate rows);
  // any legacy extra teacher records are dropped, old token/socket invalidated.
  let teacher = null;
  for (const p of [...cls.participants.values()]) if (p.role==='teacher') {
    if (!teacher) teacher = p; else cls.participants.delete(p.id);
    revokeToken(p); p.connected=false;
    if (p.ws) { try{p.ws.close(4002,'replaced');}catch(_){} p.ws=null; }
  }
  if (teacher) {
    teacher.name = name; teacher.lastJoinAt = now(); teacher.leftAt = null; teacher.kicked = false;
    teacher.hand = false; teacher.micAllowed = true; teacher.micOn = false; teacher.camOn = false; teacher.avJoined = false;
  } else {
    teacher = makeParticipant(name, 'teacher');
    cls.participants.set(teacher.id, teacher);
  }
  const raw = issueToken(teacher, TEACHER_TOKEN_TTL_MS);
  broadcastPresence(cls);
  res.json({ code: cls.code, token: raw, participantId: teacher.id, role: 'teacher', title: cls.title });
});

app.get('/api/classes/:code/state', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error: 'دسترسی ندارید.' });
  res.json({ ...snapshot(cls, me), me: { id: me.id, role: me.role, name: me.name } });
});

const FILE_TYPES = { pdf:'application/pdf', png:'image/png', jpg:'image/jpeg', jpeg:'image/jpeg',
  gif:'image/gif', webp:'image/webp', heic:'image/heic', heif:'image/heif', jfif:'image/jpeg', bmp:'image/bmp', avif:'image/avif', txt:'text/plain', doc:'application/msword',
  docx:'application/vnd.openxmlformats-officedocument.wordprocessingml.document',
  ppt:'application/vnd.ms-powerpoint',
  pptx:'application/vnd.openxmlformats-officedocument.presentationml.presentation',
  xls:'application/vnd.ms-excel',
  xlsx:'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet',
  mp3:'audio/mpeg', mp4:'video/mp4' };
function fileAuth(req,res,next){
  const cls = getClass(req,res); if(!cls) return;
  const me = auth(req,cls);
  if (!me || me.kicked) return res.status(401).json({ error:'دسترسی ندارید.' });
  if (me.role !== 'teacher') return res.status(403).json({ error:'فقط معلم می‌تواند فایل بگذارد.' });
  if (rateLimited(me.id,'upload',60,10*60e3)) return res.status(429).json({ error:'بارگذاری بیش از حد؛ کمی صبر کنید.' });
  req.cls=cls; req.me=me; next();
}
app.post('/api/classes/:code/files', fileAuth, (req,res,next)=>{
  upload.single('file')(req,res,err=>{
    if (err) return res.status(400).json({ error: err.code==='LIMIT_FILE_SIZE'
      ? 'حجم فایل بیشتر از ۲۰ مگابایت است؛ عکس یا فایل کوچک‌تری انتخاب کن.'
      : 'بارگذاری فایل ناموفق بود؛ دوباره تلاش کن.' });
    next();
  });
}, (req, res) => {
  const cls = req.cls, me = req.me;
  if (!req.file) return res.status(400).json({ error: 'فایلی انتخاب نشده است.' });
  const rawName = req.file.originalname.trim();
  let ext = (rawName.includes('.') ? rawName.split('.').pop() : '').toLowerCase().trim();
  if (!FILE_TYPES[ext]) { // phone pickers may send no/wrong extension or MIME: sniff magic bytes
    const b = req.file.buffer;
    const sniff = b.length>=3 && b[0]===0xff && b[1]===0xd8 && b[2]===0xff ? 'jpg'
      : b.subarray(0,8).equals(Buffer.from([0x89,0x50,0x4e,0x47,0x0d,0x0a,0x1a,0x0a])) ? 'png'
      : b.subarray(0,4).toString('latin1') === 'GIF8' ? 'gif'
      : b.subarray(0,4).toString('latin1') === 'RIFF' && b.subarray(8,12).toString('latin1') === 'WEBP' ? 'webp'
      : b.subarray(4,12).toString('latin1').startsWith('ftypheic') || b.subarray(4,12).toString('latin1').startsWith('ftypheix') ? 'heic'
      : b.subarray(4,12).toString('latin1').startsWith('ftypmif1') || b.subarray(4,12).toString('latin1').startsWith('ftypheif') ? 'heif'
      : b.subarray(0,5).toString('latin1') === '%PDF-' ? 'pdf' : null;
    if (sniff) ext = sniff;
    else { const byMime = Object.keys(FILE_TYPES).find(k => FILE_TYPES[k] === req.file.mimetype);
      if (byMime) ext = byMime; }
  }
  if (!req.file.size) return res.status(400).json({ error:'این فایل خالی است؛ یک فایل دیگر انتخاب کن.' });
  if (req.file.size > MAX_FILE_BYTES) return res.status(400).json({ error:'حجم فایل بیشتر از ۲۰ مگابایت است؛ عکس یا فایل کوچک‌تری انتخاب کن.' });
  if (!FILE_TYPES[ext]) return res.status(400).json({ error:'این نوع فایل مجاز نیست؛ فقط سند، عکس، صدا یا فیلم بگذار.' });
  const total = cls.files.reduce((a,f)=>a+f.size,0);
  if (total + req.file.size > 30*1024*1024) return res.status(400).json({ error:'مجموع فایل‌های کلاس به سقف ۳۰ مگابایت رسیده است.' });
  const file = {
    id: uid(), name: clean(req.file.originalname, 120) || 'file',
    size: req.file.size, mime: FILE_TYPES[ext],
    by: me.name, at: now(), buffer: req.file.buffer,
  };
  touch(cls);
  cls.files.push(file);
  if (cls.files.length > 50) {
    const removed = cls.files.splice(0, cls.files.length - 50);
    if (cls.presentedFileId && removed.some(f => f.id === cls.presentedFileId)) {
      cls.presentedFileId = null;
      broadcast(cls, { type: 'present-file', fileId: null, file: null });
    }
  }
  broadcast(cls, { type: 'files', files: snapshot(cls).files });
  res.json({ ok: true, file: { id: file.id, name: file.name, size: file.size } });
});

app.get('/api/classes/:code/files/:id', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error: 'دسترسی ندارید.' });
  if (cls.boardOnly && me.role !== 'teacher') return res.status(403).json({ error: 'حالت فقط تخته روشن است.' });
  const f = cls.files.find(x => x.id === req.params.id);
  if (!f) return res.status(404).json({ error: 'فایل پیدا نشد.' });
  res.setHeader('Content-Type', f.mime);
  res.setHeader('X-Content-Type-Options','nosniff');
  const inlineOk = req.query.inline === '1' && (f.mime.startsWith('image/') || f.mime === 'application/pdf');
  res.setHeader('Content-Disposition', `${inlineOk ? 'inline' : 'attachment'}; filename*=UTF-8''${encodeURIComponent(f.name)}`);
  res.send(f.buffer);
});


app.delete('/api/classes/:code/files/:id', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error: 'دسترسی ندارید.' });
  if (me.role !== 'teacher') return res.status(403).json({ error: 'فقط معلم می‌تواند فایل حذف کند.' });
  const i = cls.files.findIndex(x => x.id === req.params.id);
  if (i < 0) return res.status(404).json({ error: 'فایل پیدا نشد.' });
  const [removed] = cls.files.splice(i, 1);
  if (cls.presentedFileId === removed.id) {
    cls.presentedFileId = null;
    broadcast(cls, { type: 'present-file', fileId: null, file: null });
  }
  touch(cls);
  broadcast(cls, { type: 'files', files: snapshot(cls).files });
  res.json({ ok: true });
});

// ---- PDF books: teacher uploads (<=100MB), class members view/download ----
// Stored in RAM like files: restart/sleep on Render free clears them, and the
// global cap below protects the ~512MB instance from OOM.
const bookUpload = multer({ storage: multer.memoryStorage(),
  limits: { fileSize: MAX_BOOK_BYTES + 1, files: 1 } }); // +1 so exactly 100MB passes; checked below
let bookUploadBusy = false; // one at a time: a 100MB buffer already peaks RAM
const booksOf = cls => cls.books || (cls.books = []);
const publicBooks = cls => booksOf(cls).map(b => ({ id: b.id, name: b.name, size: b.size, by: b.by, at: b.at }));
app.post('/api/classes/:code/books', fileAuth, (req, res, next) => {
  if (bookUploadBusy) return res.status(429).json({ error:'یک کتاب دیگر در حال بارگذاری است؛ کمی صبر کن و دوباره تلاش کن.' });
  bookUploadBusy = true;
  bookUpload.single('file')(req, res, err => {
    bookUploadBusy = false;
    if (err) return res.status(400).json({ error: err.code==='LIMIT_FILE_SIZE'
      ? 'حجم کتاب بیشتر از ۱۰۰ مگابایت است؛ فایل کوچک‌تری انتخاب کن.'
      : 'بارگذاری کتاب ناموفق بود؛ دوباره تلاش کن.' });
    next();
  });
}, (req, res) => {
  const cls = req.cls, me = req.me;
  if (!req.file) return res.status(400).json({ error:'کتابی انتخاب نشده است؛ یک فایل PDF انتخاب کن.' });
  if (!req.file.size) return res.status(400).json({ error:'این فایل خالی است؛ یک PDF دیگر انتخاب کن.' });
  if (req.file.size > MAX_BOOK_BYTES) return res.status(400).json({ error:'حجم کتاب بیشتر از ۱۰۰ مگابایت است؛ فایل کوچک‌تری انتخاب کن.' });
  // Verify it is really a PDF (magic bytes), not just a renamed file.
  if (req.file.buffer.subarray(0,5).toString('latin1') !== '%PDF-')
    return res.status(400).json({ error:'این فایل PDF واقعی نیست؛ کتاب را با قالب PDF انتخاب کن.' });
  let total = 0; for (const c of classes.values()) for (const b of (c.books||[])) total += b.size;
  if (total + req.file.size > MAX_BOOK_TOTAL_BYTES)
    return res.status(400).json({ error:'حافظه کتاب‌های سایت پر شده است؛ اول یک کتاب قدیمی را حذف کن.' });
  const title = clean(req.body && req.body.title, 120)
    || clean(req.file.originalname.replace(/\.pdf$/i,''), 120) || 'کتاب درسی';
  const book = { id: uid(), name: title, size: req.file.size, by: me.name, at: now(), buffer: req.file.buffer };
  booksOf(cls).push(book); touch(cls);
  broadcast(cls, { type:'books', books: publicBooks(cls) });
  res.json({ ok:true, book:{ id:book.id, name:book.name, size:book.size } });
});
app.get('/api/classes/:code/books/:id', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error:'دسترسی ندارید؛ اول وارد کلاس شو.' });
  if (cls.boardOnly && me.role !== 'teacher') return res.status(403).json({ error:'حالت فقط تخته روشن است.' });
  const b = booksOf(cls).find(x => x.id === req.params.id);
  if (!b) return res.status(404).json({ error:'کتاب پیدا نشد.' });
  res.setHeader('Content-Type','application/pdf');
  res.setHeader('X-Content-Type-Options','nosniff');
  res.setHeader('Content-Disposition', `${req.query.inline==='1'?'inline':'attachment'}; filename*=UTF-8''${encodeURIComponent(b.name + '.pdf')}`);
  res.send(b.buffer);
});
app.delete('/api/classes/:code/books/:id', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error:'دسترسی ندارید.' });
  if (me.role !== 'teacher') return res.status(403).json({ error:'فقط معلم می‌تواند کتاب را حذف کند.' });
  const i = booksOf(cls).findIndex(x => x.id === req.params.id);
  if (i < 0) return res.status(404).json({ error:'کتاب پیدا نشد.' });
  booksOf(cls).splice(i,1); touch(cls);
  broadcast(cls, { type:'books', books: publicBooks(cls) });
  res.json({ ok:true });
});

// Time-limited TURN credentials for Metered OpenRelay static-auth endpoint.
// The old static username/password pair is stale (no relay candidates);
// coturn REST scheme: username=expiry, credential=base64(HMAC-SHA1(secret, username)).
app.post('/api/classes/:code/ice', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error: 'دسترسی ندارید.' });
  const exp = Math.floor(now() / 1000) + 6 * 3600;
  const username = String(exp);
  const credential = crypto.createHmac('sha1', 'openrelayprojectsecret').update(username).digest('base64');
  res.json({ iceServers: [
    { urls: 'stun:stun.l.google.com:19302' },
    { urls: 'stun:stun1.l.google.com:19302' },
    { urls: 'turn:staticauth.openrelay.metered.ca:80', username, credential },
    { urls: 'turn:staticauth.openrelay.metered.ca:443', username, credential },
    { urls: 'turn:staticauth.openrelay.metered.ca:443?transport=tcp', username, credential },
    { urls: 'turns:staticauth.openrelay.metered.ca:443?transport=tcp', username, credential },
  ]});
});

// One-time, 30-second WebSocket ticket so the session token never appears in a URL.
const wsTickets = new Map(); // hash(ticket) -> {code, participantId, exp}
app.post('/api/classes/:code/ws-ticket', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  if (!me || me.kicked) return res.status(401).json({ error: 'دسترسی ندارید.' });
  const raw = token();
  wsTickets.set(hash(raw), { code: cls.code, participantId: me.id, exp: now() + 30000 });
  if (wsTickets.size > 500) for (const [k,v] of wsTickets) if (v.exp < now()) wsTickets.delete(k);
  res.json({ ticket: raw });
});

app.get('/api/classes/:code/attendance.csv', (req, res) => {
  const cls = getClass(req, res); if (!cls) return;
  const me = auth(req, cls);
  const t = String(req.headers['x-token'] || '');
  const grant = cls.reportGrant;
  if (grant && grant.exp <= now()) cls.reportGrant = null;
  const grantOk = !!(t && grant && grant.exp > now() && safeEq(grant.hash, hash(t)));
  if (!(me && me.role === 'teacher') && !grantOk)
    return res.status(401).json({ error: 'فقط معلم می‌تواند گزارش بگیرد.' });
  // Only reportGrant (old teacher token, 30 min, this report only) or a live
  // teacher session. Teacher session: current report, except right after
  // re-login (teacher alone, previous report archived) where the previous
  // session's report is what they need.
  const hasStudents = [...cls.participants.values()].some(p => p.role === 'student');
  const csv = grantOk && !(me && me.role==='teacher') ? grant.csv
    : (!hasStudents && cls.lastAttendanceCsv) ? cls.lastAttendanceCsv : attendanceCsv(cls);
  res.setHeader('Content-Type', 'text/csv; charset=utf-8');
  res.setHeader('X-Content-Type-Options','nosniff');
  res.setHeader('Content-Disposition', `attachment; filename*=UTF-8''${encodeURIComponent('حضور و غیاب ' + cls.title + '.csv')}`);
  res.send(csv);
});

app.use('/api', (_req, res) => res.status(404).json({ error: 'این نشانی پیدا نشد.' }));

// ---------- WebSocket ----------
const server = http.createServer(app);
const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 512 * 1024 });

wss.on('connection', (ws, req) => {
  const origin = req.headers.origin;
  if (origin) { try { if (new URL(origin).host !== req.headers.host) { ws.close(4005,'bad origin'); return; } }
    catch(_){ ws.close(4005,'bad origin'); return; } }
  const url = new URL(req.url, 'http://x');
  const cls = classes.get(url.searchParams.get('code') || '');
  const ticketRaw = url.searchParams.get('ticket') || '';
  let me = null;
  if (cls && ticketRaw) {
    const rec = wsTickets.get(hash(ticketRaw));
    wsTickets.delete(hash(ticketRaw)); // one-time use, even on failure
    if (rec && rec.code === cls.code && rec.exp >= now()) me = cls.participants.get(rec.participantId) || null;
  }
  if (!cls || !me || me.kicked || tokenExpired(me)) { if (me && tokenExpired(me)) { revokeToken(me); } try { ws.close(4001, 'unauthorized'); } catch (_) {} return; }

  if (me.ws && me.ws !== ws) { try { me.ws.close(4002, 'replaced'); } catch (_) {} }
  me.ws = ws; me.connected = true; me.lastJoinAt = now(); me.leftAt = null; touch(cls);
  if (!me.sessionStart) me.sessionStart = now();
  if (me.role === 'teacher') cls.teacherAway = false;
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });

  ws.send(JSON.stringify({ type: 'snapshot', state: snapshot(cls, me), me: { id: me.id, role: me.role, name: me.name } }));
  broadcastPresence(cls);

  const isTeacher = () => me.role === 'teacher';
  const canWriteBoard = () => isTeacher() || (!cls.boardOnly && (!cls.boardLocked || cls.presenterId === me.id));

  const buckets = new Map();
  const wsRate = (key,max) => { const t=now(); const arr=(buckets.get(key)||[]).filter(x=>t-x<10000);
    arr.push(t); buckets.set(key,arr); return arr.length>max; };
  ws.on('message', raw => {
    if (raw.length > 512*1024) return;
    let m; try { m = JSON.parse(raw.toString()); } catch (_) { return; }
    if (!m || typeof m.type !== 'string') return;
    touch(cls);
    if (tokenExpired(me)) { revokeToken(me); try{ws.close(4001,'token expired');}catch(_){} return; }
    if (cls.ended || me.kicked) return; // no signaling or anything after end/kick
    if (wsRate('all',1500)) return;
    const limits = { chat:20, 'board-op':700, 'anno-op':900, signal:300, hand:30, 'poll-vote':30 };
    if (limits[m.type] && wsRate(m.type, limits[m.type])) return;

    switch (m.type) {
      case 'chat': {
        if (cls.boardOnly) { ws.send(JSON.stringify({type:'notice',text:'حالت فقط تخته روشن است؛ صدا و گفتگو در شاد است.'})); return; }
        // Chat modes (Skyroom-style, teacher-controlled): public | teacher (private to teacher) | closed.
        const mode = chatModeOf(cls);
        if (!isTeacher() && mode === 'closed') {
          ws.send(JSON.stringify({type:'notice',text:'گفتگو توسط معلم بسته شده است؛ نمی‌توانی پیام بفرستی.'})); return; }
        const priv = !isTeacher() && (mode === 'teacher' || !!m.private);
        const text = clean(m.text, 1000); if (!text) return;
        const msg = { id: uid(), from: me.id, name: me.name, role: me.role, text, at: now(), private: priv };
        cls.chat.push(msg); if (cls.chat.length > MAX_CHAT) cls.chat.splice(0, cls.chat.length - MAX_CHAT);
        if (priv) {
          for (const p of cls.participants.values())
            if ((p.id===me.id || p.role==='teacher') && p.ws && p.ws.readyState===1)
              try { p.ws.send(JSON.stringify({ type:'chat', msg })); } catch(_){}
        } else broadcast(cls, { type: 'chat', msg });
        break;
      }
      case 'chat-pin': { // teacher pins/unpins a message (Skyroom/Fanotech)
        if (!isTeacher()) return;
        cls.pinnedChat = m.id ? (cls.chat.find(x=>x.id===m.id && !x.private) || null) : null;
        broadcast(cls, { type:'chat-pin', pinnedChat: cls.pinnedChat });
        break;
      }
      case 'chat-clear': { // teacher clears chat history for everyone
        if (!isTeacher()) return;
        cls.chat = []; cls.pinnedChat = null;
        broadcast(cls, { type:'chat-clear' });
        broadcast(cls, { type:'notice', text:'گفتگو توسط معلم پاک شد.' });
        break;
      }
      case 'lower-hands': { // teacher lowers all raised hands
        if (!isTeacher()) return;
        for (const p of cls.participants.values()) p.hand = false;
        broadcastPresence(cls);
        break;
      }
      case 'random-pick': { // Fanotech-style random student picker (teacher only)
        if (!isTeacher()) return;
        const pool = [...cls.participants.values()].filter(p=>p.role==='student' && p.connected && !p.kicked);
        if (!pool.length) { ws.send(JSON.stringify({type:'notice',text:'دانش‌آموز حاضری برای انتخاب تصادفی نیست.'})); return; }
        const picked = pool[crypto.randomInt(pool.length)];
        broadcast(cls, { type:'random-pick', id: picked.id, name: picked.name });
        break;
      }
      case 'board-op': {
        if (!canWriteBoard()) return;
        const op = m.op; if (!op || typeof op !== 'object') return;
        const page = Math.min(Math.max(0, m.page | 0), cls.boardPages.length - 1);
        if (cls.boardPages[page].length >= MAX_BOARD_OPS_PER_PAGE) return;
        const safe = sanitizeOp(op, me.id); if (!safe) return;
        const pts = safe.kind==='stroke' ? safe.points.length : 1;
        if ((cls.boardPoints||0) + pts > 200000) return;
        cls.boardPoints = (cls.boardPoints||0) + pts;
        cls.boardPages[page].push(safe);
        cls.redoStack = [];
        broadcast(cls, { type: 'board-op', page, op: safe }, me.id);
        break;
      }
      case 'board-undo': {
        if (!canWriteBoard()) return;
        const page = Math.min(Math.max(0, m.page | 0), cls.boardPages.length - 1);
        let arr = cls.boardPages[page];
        for (let i = arr.length - 1; i >= 0; i--) {
          if (arr[i].by === me.id || isTeacher()) {
            const sid = arr[i].strokeId;
            const removed = sid ? arr.filter(o => o.strokeId === sid) : [arr[i]];
            if (!cls.redoStack) cls.redoStack = [];
            cls.redoStack.push({ page, ops: removed });
            if (cls.redoStack.length > 50) cls.redoStack.shift();
            if (sid) cls.boardPages[page] = arr.filter(o => o.strokeId !== sid);
            else arr.splice(i, 1);
            recountBoardPoints(cls); // undo frees points across all pages correctly
            break;
          }
        }
        broadcast(cls, { type: 'board-sync', board: { pages: cls.boardPages, currentPage: cls.currentPage } });
        break;
      }
      case 'board-redo': {
        if (!canWriteBoard()) return;
        const item = cls.redoStack && cls.redoStack.pop();
        if (item && cls.boardPages[item.page]) {
          cls.boardPages[item.page].push(...item.ops);
          recountBoardPoints(cls);
        }
        broadcast(cls, { type: 'board-sync', board: { pages: cls.boardPages, currentPage: cls.currentPage } });
        break;
      }
      case 'board-request': {
        if (m.all) { // full resync after reconnect (board-only mode)
          if (wsRate('board-all', 6)) break;
          ws.send(JSON.stringify({ type: 'board-sync', board: { pages: cls.boardPages, currentPage: cls.currentPage } }));
          break;
        }
        const page = Math.min(Math.max(0, m.page | 0), cls.boardPages.length - 1);
        ws.send(JSON.stringify({ type: 'board-page-data', page, ops: cls.boardPages[page] }));
        break;
      }
      case 'board-page': {
        if (!isTeacher() && (cls.boardOnly || cls.presenterId !== me.id)) return;
        let page = m.page | 0;
        if (m.add && cls.boardPages.length < 30) { cls.boardPages.push([]); page = cls.boardPages.length - 1; }
        cls.currentPage = Math.min(Math.max(0, page), cls.boardPages.length - 1);
        broadcast(cls, { type: 'board-page', currentPage: cls.currentPage, pageCount: cls.boardPages.length });
        break;
      }
      case 'board-clear': {
        if (!isTeacher() && (cls.boardOnly || cls.presenterId !== me.id)) return;
        const page = Math.min(Math.max(0, m.page | 0), cls.boardPages.length - 1);
        cls.boardPages[page] = []; cls.redoStack = []; recountBoardPoints(cls); // other pages keep their points
        broadcast(cls, { type: 'board-sync', board: { pages: cls.boardPages, currentPage: cls.currentPage } });
        break;
      }
      case 'hand': {
        if (cls.boardOnly) return;
        me.hand = !!m.up;
        broadcastPresence(cls);
        if (me.hand) broadcast(cls, { type: 'hand-raised', id: me.id, name: me.name });
        break;
      }
      case 'allow-mic': {
        if (!isTeacher() || cls.boardOnly) return;
        const target = cls.participants.get(m.id); if (!target || target.kicked || target.role !== 'student') return;
        target.micAllowed = !!m.allow;
        if (!m.allow) target.micOn = false;
        if (m.allow) target.hand = false;
        broadcast(cls, { type: 'mic-permission', id: target.id, allow: target.micAllowed });
        broadcastPresence(cls);
        break;
      }
      case 'mute-all': {
        if (!isTeacher() || cls.boardOnly) return;
        for (const p of cls.participants.values()) if (p.role === 'student') { p.micAllowed = false; p.micOn = false; }
        broadcast(cls, { type: 'mic-permission', id: 'all', allow: false });
        broadcastPresence(cls);
        break;
      }
      case 'kick': {
        if (!isTeacher()) return;
        const target = cls.participants.get(m.id); if (!target || target.role === 'teacher') return;
        target.kicked = true; target.connected = false;
        if (!cls.bannedNames) cls.bannedNames = new Set();
        if (!cls.bannedDevices) cls.bannedDevices = new Set();
        cls.bannedNames.add(normalizeName(target.name));
        if (target.deviceId) cls.bannedDevices.add(target.deviceId);
        revokeToken(target);
        if (cls.presenterId === target.id) {
          cls.presenterId = null;
          broadcast(cls, { type: 'presenter', presenterId: null });
        }
        if (target.sessionStart) { target.totalMs += now() - target.sessionStart; target.sessionStart = null; }
        target.leftAt = now();
        if (target.ws) { try { target.ws.send(JSON.stringify({ type: 'kicked' })); target.ws.close(4003, 'kicked'); } catch (_) {} }
        broadcastPresence(cls);
        break;
      }
      case 'media-state': {
        if (cls.boardOnly) { me.micOn=false; me.camOn=false; me.avJoined=false; broadcastPresence(cls); break; }
        me.micOn = !!m.micOn && (me.micAllowed || isTeacher() || cls.presenterId === me.id);
        me.camOn = !!m.camOn && (isTeacher() || cls.presenterId === me.id);
        me.avJoined = !!m.avJoined;
        broadcastPresence(cls);
        break;
      }
      case 'av-join': {
        if (cls.boardOnly) { me.avJoined=false; me.micOn=false; me.camOn=false; return; }
        me.avJoined = true;
        me.avEpoch = (me.avEpoch || 0) + 1;
        broadcast(cls, { type: 'av-join', id: me.id, epoch: me.avEpoch }, me.id);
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
        if (cls.boardOnly) return; // site audio/video disabled in board-only mode
        // Do not drop signaling because av-join has not been processed yet:
        // a single lost offer/hello left voice stuck in "connecting" forever.
        // Sender/target only need to be connected participants of this class.
        if (!m.data || typeof m.data!=='object') return;
        if (JSON.stringify(m.data).length > 20000) return;
        if (m.data.sdp && (!['offer','answer'].includes(m.data.sdp.type) || typeof m.data.sdp.sdp !== 'string' || m.data.sdp.sdp.length > 20000)) return;
        if (!m.data.sdp && !m.data.candidate && !m.data.restart && !m.data.hello) return;
        const target = cls.participants.get(m.to);
        if (target && target.id !== me.id && target.connected && !target.kicked && target.ws && target.ws.readyState === 1) {
          try { target.ws.send(JSON.stringify({ type: 'signal', from: me.id, data: m.data })); } catch (_) {}
        }
        break;
      }
      case 'poll-create': {
        if (!isTeacher() || cls.boardOnly) return;
        const question = clean(m.question, 200);
        const options = (Array.isArray(m.options) ? m.options : []).map(o => clean(o, 80)).filter(Boolean).slice(0, 6);
        if (!question || options.length < 2) return;
        cls.poll = { id: uid(), question, options, open: true, votes: {} };
        broadcastPoll(cls);
        break;
      }
      case 'poll-vote': {
        if (cls.boardOnly || !cls.poll || !cls.poll.open) return;
        if (m.pollId && m.pollId !== cls.poll.id) return;
        const idx = m.index | 0;
        if (idx < 0 || idx >= cls.poll.options.length) return;
        cls.poll.votes[me.id] = idx;
        broadcastPoll(cls);
        break;
      }
      case 'poll-close': {
        if (!isTeacher() || !cls.poll) return;
        cls.poll.open = false;
        broadcastPoll(cls);
        break;
      }
      case 'settings': { // teacher-only locks
        if (!isTeacher()) return;
        if (typeof m.entryLocked === 'boolean') cls.entryLocked = m.entryLocked;
        if (CHAT_MODES.includes(m.chatMode)) cls.chatMode = m.chatMode;
        else if (typeof m.chatLocked === 'boolean') cls.chatMode = m.chatLocked ? 'closed' : 'public';
        cls.chatLocked = chatModeOf(cls) !== 'public';
        if (typeof m.boardLocked === 'boolean') cls.boardLocked = m.boardLocked;
        if (typeof m.boardOnly === 'boolean' && m.boardOnly !== !!cls.boardOnly) {
          cls.boardOnly = m.boardOnly;
          if (cls.boardOnly) {
            // Voice is in Shad: kill site AV for everyone, students become view-only.
            cls.presenterId = null; cls.presentedFileId = null; cls.presentedBookId = null;
            for (const p of cls.participants.values()) { p.avJoined=false; p.micOn=false; p.camOn=false; p.hand=false; }
            broadcast(cls, { type: 'presenter', presenterId: null });
            broadcast(cls, { type: 'av-leave', id: 'all' });
            broadcastPresence(cls);
          }
        }
        broadcast(cls, { type: 'settings', settings: settingsOf(cls) });
        break;
      }
      case 'make-presenter': {
        if (!isTeacher() || cls.boardOnly) return;
        const target = m.id ? cls.participants.get(m.id) : null;
        cls.presenterId = (target && !target.kicked && target.role === 'student') ? target.id : null;
        broadcast(cls, { type: 'presenter', presenterId: cls.presenterId });
        broadcastPresence(cls);
        break;
      }
      case 'present-file': {
        if (!isTeacher() || cls.boardOnly) return;
        const f = m.fileId ? cls.files.find(x => x.id === m.fileId) : null;
        cls.presentedFileId = f ? f.id : null;
        if (f) { cls.presentedBookId = null; cls.presentedPage = 1; }
        broadcast(cls, { type: 'present-file', fileId: cls.presentedFileId,
          file: f ? { id: f.id, name: f.name, size: f.size, mime: f.mime, by: f.by, at: f.at } : null });
        break;
      }
      case 'present-book': {
        if (!isTeacher() || cls.boardOnly) return;
        const bk = m.bookId ? booksOf(cls).find(x => x.id === m.bookId) : null;
        cls.presentedBookId = bk ? bk.id : null;
        if (bk) { cls.presentedFileId = null; cls.presentedPage = Math.max(1, Math.min(2000, m.page|0 || 1)); }
        broadcast(cls, { type: 'present-book', bookId: cls.presentedBookId, page: cls.presentedPage||1,
          book: bk ? { id: bk.id, name: bk.name, size: bk.size, by: bk.by, at: bk.at } : null });
        break;
      }
      case 'present-page': {
        if (!isTeacher() || cls.boardOnly) return;
        if (!cls.presentedBookId && !cls.presentedFileId) return;
        cls.presentedPage = Math.max(1, Math.min(2000, m.page|0 || 1));
        broadcast(cls, { type: 'present-page', page: cls.presentedPage });
        break;
      }
      case 'anno-op': case 'anno-clear': case 'anno-undo': {
        if (!isTeacher() || cls.boardOnly) return; // only teacher annotates
        const key = typeof m.key === 'string' ? m.key.slice(0, 80) : '';
        const mm = /^(file|book):([A-Za-z0-9_-]+):(\d{1,4})$/.exec(key);
        if (!mm) return;
        const exists = mm[1] === 'file' ? cls.files.some(x => x.id === mm[2]) : booksOf(cls).some(x => x.id === mm[2]);
        if (!exists) return;
        if (!cls.annotations) cls.annotations = {};
        if (m.type === 'anno-clear') {
          cls.annotations[key] = [];
          broadcast(cls, { type: 'anno-clear', key });
          break;
        }
        if (m.type === 'anno-undo') {
          const arr = cls.annotations[key] || [];
          const last = arr[arr.length - 1];
          if (last) cls.annotations[key] = arr.filter(o => o.strokeId !== last.strokeId);
          broadcast(cls, { type: 'anno-sync', key, ops: cls.annotations[key] || [] });
          break;
        }
        const op = m.op; if (!op || typeof op !== 'object' || !Array.isArray(op.points)) return;
        const num = v => (typeof v === 'number' && isFinite(v)) ? Math.min(1, Math.max(0, v)) : null;
        const points = op.points.slice(0, 40).map(p => [num(p[0]), num(p[1])]).filter(p => p[0] !== null && p[1] !== null);
        if (points.length < 1) return;
        const safe = { strokeId: String(op.strokeId||'').slice(0, 40) || uid(), points,
          color: /^#[0-9a-fA-F]{6}$/.test(op.color||'') ? op.color : '#dc2626',
          size: Math.min(0.05, Math.max(0.001, Number(op.size) || 0.006)),
          alpha: Math.min(1, Math.max(0.15, Number(op.alpha) || 1)) };
        const arr = cls.annotations[key] || (cls.annotations[key] = []);
        if (arr.length >= 4000) return;
        arr.push(safe);
        broadcast(cls, { type: 'anno-op', key, op: safe }, me.id);
        break;
      }
      case 'set-schedule': {
        if (!isTeacher()) return;
        const startAt = Number(m.startAt) || null, endAt = Number(m.endAt) || null;
        if (startAt && endAt && endAt <= startAt) {
          ws.send(JSON.stringify({type:'notice',text:'ساعت پایان باید بعد از ساعت شروع باشد.'})); return; }
        if (endAt && endAt <= now()) {
          ws.send(JSON.stringify({type:'notice',text:'ساعت پایان گذشته است؛ ساعت درستی انتخاب کن.'})); return; }
        if (startAt && startAt > now() + 7*24*3600e3) {
          ws.send(JSON.stringify({type:'notice',text:'شروع کلاس را حداکثر تا یک هفته دیگر می‌توان تنظیم کرد.'})); return; }
        if (startAt && endAt && endAt - startAt > 6*3600e3) {
          ws.send(JSON.stringify({type:'notice',text:'مدت کلاس حداکثر شش ساعت می‌تواند باشد.'})); return; }
        cls.schedule = { startAt, endAt };
        if (startAt && startAt > now()) cls.entryOpen = false;
        if (startAt && startAt <= now()) cls.entryOpen = true;
        broadcast(cls, { type: 'schedule', schedule: cls.schedule, entryOpen: cls.entryOpen, serverNow: now() });
        break;
      }
      case 'start-now': { // teacher opens entry early / immediately
        if (!isTeacher()) return;
        cls.entryOpen = true; cls.sessionActive = true; cls.ended = false; cls.entryLocked = false;
        if (!cls.schedule.startAt || cls.schedule.startAt > now()) cls.schedule.startAt = now();
        if (cls.schedule.endAt && cls.schedule.endAt <= now()) cls.schedule.endAt = null;
        broadcast(cls, { type: 'settings', settings: settingsOf(cls) });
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
        endSession(cls);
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
    const strokeId = /^[A-Za-z0-9_-]{1,48}$/.test(op.strokeId || '') ? op.strokeId : null;
    return { id: uid(), kind: 'stroke', tool: ['eraser','highlighter'].includes(op.tool) ? op.tool : 'pen', points, color, size, by, strokeId };
  }
  if (op.kind === 'shape' && ['line', 'rect', 'circle', 'triangle'].includes(op.shape)) {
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
      createdAt: now(), lastActivityAt: now(), ended: false, teacherAway: false, sessionActive: false,
      teacherPinHash: hash(derivePin(slug)),
      entryLocked: false, chatLocked: false, chatMode: 'public', boardLocked: true, boardOnly: false,
      schedule: { startAt: null, endAt: null }, entryOpen: false,
      presenterId: null, presentedFileId: null, presentedBookId: null, presentedPage: 1, annotations: {},
      participants: new Map(), bannedNames:new Set(), bannedDevices:new Set(), boardPoints:0, lastAttendanceCsv:null, lastAttendanceId:null, sessionSeq:1, boardPages: [[]], currentPage: 0, chat: [], pinnedChat: null, files: [], poll: null,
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
      endSession(cls);
    }
  }
  for (const [k,arr] of rl) { const fresh=arr.filter(x=>now()-x<3600e3);
    if (fresh.length) rl.set(k,fresh); else rl.delete(k); }
  for (const [k,v] of authFails) if ((v.until && v.until<now()) || (!v.until && now()-v.lastAt>AUTH_LOCK_MS)) authFails.delete(k);
  for (const [k,g] of authGlobalFails) { g.times=g.times.filter(t=>now()-t<AUTH_LOCK_MS);
    if (!g.times.length && (!g.until || g.until<now())) authGlobalFails.delete(k); }
  const cutoff = now() - 24 * 3600 * 1000;
  for (const [code, cls] of classes) {
    if (GRADES.some(g=>g[0]===code)) continue; // fixed grade classes are permanent
    if (cls.sessionActive) continue; // never delete mid-session
    if ([...cls.participants.values()].some(p=>p.connected)) continue;
    if ((cls.lastActivityAt || cls.createdAt) < cutoff) classes.delete(code);
  }
}, 5000).unref();

server.listen(PORT, () => console.log(`Niayesh2 classroom listening on :${PORT}`));
