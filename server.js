// خادم No Name — حسابات، أصدقاء، غرف صوتية، فيديو، ورسائل خاصة
// Node.js بدون أي مكتبات خارجية. التشغيل: node server.js
// الدخول: (1) بريد/جوال + كلمة مرور، أو (2) كود يوصل للبريد (الطريقة القديمة).
'use strict';
const http = require('http');
const net = require('net');
const tls = require('tls');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const zlib = require('zlib');

// ---------- الإعدادات من متغيرات البيئة ----------
const PORT = parseInt(process.env.PORT || '3000', 10);
const DATA_FILE = process.env.DATA_FILE || path.join(__dirname, 'data.json');
const UPLOADS_DIR = process.env.UPLOADS_DIR || path.join(__dirname, 'uploads');
const SMTP = {
  host: process.env.SMTP_HOST || '',
  port: parseInt(process.env.SMTP_PORT || '587', 10),
  user: process.env.SMTP_USER || '',
  pass: process.env.SMTP_PASS || '',
  from: process.env.SMTP_FROM || process.env.SMTP_USER || '',
  secure: (process.env.SMTP_SECURE || '') === 'true' // true لمنفذ 465
};
const smtpReady = !!(SMTP.host && SMTP.user && SMTP.pass && SMTP.from);

const CODE_TTL_MS = 10 * 60 * 1000;      // الكود ينتهي بعد 10 دقائق
const RESEND_WAIT_MS = 60 * 1000;        // إعادة الإرسال بعد دقيقة
const MAX_CODE_ATTEMPTS = 5;             // حد محاولات إدخال الكود
const MAX_CODES_PER_HOUR = 5;            // حد طلبات الكود للبريد الواحد بالساعة
const SESSION_TTL_MS = 30 * 24 * 60 * 60 * 1000; // الجلسة 30 يوم
const MAX_VIDEO_BYTES = 20 * 1024 * 1024;        // أكبر فيديو 20MB
const MAX_JSON_BYTES = 256 * 1024;
const MAX_VAULT_CONTACTS = 5000;      // أقصى أرقام في مستودع الحساب
const MAX_VAULT_MEDIA_ITEMS = 300;    // أقصى صور/فيديوهات في المستودع
const MAX_VAULT_MEDIA_BYTES = 200 * 1024 * 1024; // سعة مستودع الوسائط للحساب
const VIDEO_EXTS = {
  '.mp4': 'video/mp4', '.m4v': 'video/mp4', '.mov': 'video/quicktime',
  '.webm': 'video/webm', '.mkv': 'video/x-matroska',
  '.avi': 'video/x-msvideo', '.3gp': 'video/3gpp'
};

// ---------- أدوات عامة ----------
function sha256(s) { return crypto.createHash('sha256').update(s).digest('hex'); }
function newToken() { return crypto.randomBytes(32).toString('hex'); }
function newId(prefix) { return prefix + crypto.randomBytes(8).toString('hex'); }
function nowIso() { return new Date().toISOString(); }
function cleanText(v, max) {
  if (v === undefined || v === null) return '';
  return String(v).trim().slice(0, max || 500);
}
function validEmail(v) { return /^[^@\s]+@[^@\s]+\.[^@\s]+$/.test(v); }
function normalizePhone(v) { return String(v || '').replace(/[\s\-()]/g, ''); }
function validPhone(v) { return /^\+?\d{7,15}$/.test(v); }

// تجزئة كلمة المرور / الرقم السري للغرفة: scrypt بملح عشوائي لكل واحد
function hashSecret(secret) {
  const salt = crypto.randomBytes(16).toString('hex');
  const hash = crypto.scryptSync(String(secret), salt, 64, { N: 16384, r: 8, p: 1 }).toString('hex');
  return ['scrypt', 16384, 8, 1, salt, hash].join('$');
}
function verifySecret(secret, stored) {
  try {
    const parts = String(stored || '').split('$');
    if (parts.length !== 6 || parts[0] !== 'scrypt') return false;
    const expected = Buffer.from(parts[5], 'hex');
    const actual = crypto.scryptSync(String(secret), parts[4], expected.length, {
      N: parseInt(parts[1], 10), r: parseInt(parts[2], 10), p: parseInt(parts[3], 10)
    });
    return actual.length === expected.length && crypto.timingSafeEqual(actual, expected);
  } catch (_) { return false; }
}

// ---------- حفظ البيانات في ملف محلي + ترحيل آمن للبيانات القديمة ----------
let db = { accounts: {}, sessions: {}, rooms: {}, videos: {}, stories: {}, messages: [], calls: [], invites: [], signals: [] };
try {
  if (fs.existsSync(DATA_FILE)) db = JSON.parse(fs.readFileSync(DATA_FILE, 'utf8'));
} catch (e) { console.error('تعذر قراءة ملف البيانات، نبدأ من جديد:', e.message); }
db.accounts = db.accounts || {};
db.sessions = db.sessions || {};
db.rooms = db.rooms || {};
db.videos = db.videos || {};
db.messages = Array.isArray(db.messages) ? db.messages : [];
const typingAt = new Map(); // 'from>to' -> timestamp (ذاكرة فقط)
db.calls = Array.isArray(db.calls) ? db.calls : [];
db.signals = Array.isArray(db.signals) ? db.signals : [];
db.invites = Array.isArray(db.invites) ? db.invites : [];
db.stories = (db.stories && typeof db.stories === 'object' && !Array.isArray(db.stories)) ? db.stories : {};
db.roomMessages = Array.isArray(db.roomMessages) ? db.roomMessages : [];
db.roomPolls = (db.roomPolls && typeof db.roomPolls === 'object' && !Array.isArray(db.roomPolls)) ? db.roomPolls : {};
db.vaultContacts = (db.vaultContacts && typeof db.vaultContacts === 'object' && !Array.isArray(db.vaultContacts)) ? db.vaultContacts : {};
db.vaultMedia = (db.vaultMedia && typeof db.vaultMedia === 'object' && !Array.isArray(db.vaultMedia)) ? db.vaultMedia : {};

function saveDb() {
  fs.mkdirSync(path.dirname(DATA_FILE), { recursive: true });
  const tmp = DATA_FILE + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(db, null, 2));
  fs.renameSync(tmp, DATA_FILE);
}

function allAccounts() { return Object.values(db.accounts); }
function accountById(id) {
  if (!id) return null;
  const wanted = String(id);
  return allAccounts().find(a => a.id === wanted) || null;
}
function blockedEither(a,b){ if(!a||!b) return false; return (a.blocked||[]).includes(b.id)||(b.blocked||[]).includes(a.id); }
function newNumericId() {
  while (true) {
    // أيدي رقمي 8 أرقام فقط، وأوله لا يكون صفراً
    const id = String(10000000 + crypto.randomInt(90000000));
    if (!accountById(id)) return id;
  }
}

// يكمّل الحقول الناقصة في حساب قديم (من زمن كود البريد فقط) بدون حذف أي شيء
function ensureAccountFields(account, key) {
  let changed = false;
  const set = (field, value) => { if (account[field] === undefined) { account[field] = value; changed = true; } };
  if (!/^\d{8}$/.test(String(account.id || ''))) {
    // الأيدي القديم كان بصيغة GMR-123456 — نستبدله برقمي 8 أرقام
    if (/^\d{8}$/.test(String(account.gamerId || '')) && !allAccounts().some(a => a !== account && a.id === account.gamerId)) {
      account.id = String(account.gamerId);
    } else {
      account.id = newNumericId();
    }
    changed = true;
  }
  if (account.gamerId !== account.id) { account.gamerId = account.id; changed = true; }
  if (key && validEmail(key)) set('email', key);
  set('email', null); set('phone', null);
  set('identifier', account.email || account.phone || key || null);
  set('passwordHash', null);
  const fallbackName = account.email ? account.email.split('@')[0] : ('لاعب ' + account.id.slice(-4));
  if (!account.displayName) { account.displayName = account.name || fallbackName; changed = true; }
  if (account.name !== account.displayName) { account.name = account.displayName; changed = true; }
  set('bio', ''); set('game', ''); set('status', 'offline');
  set('age', null); set('hideAge', false);
  set('visibleInSearch', true); // يظهر في البحث والمقترحين والعام، إلا إذا أخفى نفسه
  if (account.photo === undefined) { account.photo = account.avatarUrl || account.avatar || ''; changed = true; }
  if (account.avatarUrl !== account.photo) { account.avatarUrl = account.photo; changed = true; }
  if (!Array.isArray(account.friends)) { account.friends = []; changed = true; }
  if (!Array.isArray(account.blocked)) { account.blocked = []; changed = true; }
  account.blocked = [...new Set(account.blocked.map(String))].filter(f => f !== account.id);
  account.friends = [...new Set(account.friends.map(String))].filter(f => f !== account.id);
  for (const field of ['friendRequestsIn', 'friendRequestsOut']) {
    if (!Array.isArray(account[field])) { account[field] = []; changed = true; }
    account[field] = [...new Set(account[field].map(String))]
      .filter(f => f !== account.id && !account.friends.includes(f));
  }
  set('createdAt', nowIso()); set('lastLoginAt', null);
  return changed;
}

function migrateDb() {
  let changed = false;
  for (const [key, account] of Object.entries(db.accounts)) {
    if (account && typeof account === 'object') changed = ensureAccountFields(account, key) || changed;
  }
  for (const session of Object.values(db.sessions)) {
    if (session && !session.userId && session.email && db.accounts[session.email]) {
      session.userId = db.accounts[session.email].id; changed = true;
    }
  }
  for (const room of Object.values(db.rooms)) {
    if (!Array.isArray(room.members)) { room.members = []; changed = true; }
    if (room.pinHash === undefined) { room.pinHash = null; changed = true; }
    if (room.game === undefined) { room.game = ''; changed = true; }
    if (!room.voiceMembers || typeof room.voiceMembers !== 'object' || Array.isArray(room.voiceMembers)) { room.voiceMembers = {}; changed = true; }
  }
  for (const video of Object.values(db.videos)) {
    if (!video.privacy) { video.privacy = video.isPublic === false ? 'private' : 'public'; changed = true; }
  }
  if (changed) saveDb();
  return changed;
}
fs.mkdirSync(UPLOADS_DIR, { recursive: true });
migrateDb();

// الأكواد في الذاكرة فقط (لا تنحفظ على القرص)
const pendingCodes = new Map(); // email -> {hash, expiresAt, attempts, lastSentAt, sentThisHour:[timestamps]}

// ---------- إرسال البريد عبر SMTP (بدون مكتبات) ----------
function smtpSend(to, subject, bodyText) {
  return new Promise((resolve, reject) => {
    const message = [
      'From: No Name <' + SMTP.from + '>',
      'To: ' + to,
      'Subject: =?UTF-8?B?' + Buffer.from(subject, 'utf8').toString('base64') + '?=',
      'MIME-Version: 1.0',
      'Content-Type: text/plain; charset=UTF-8',
      '',
      bodyText
    ].join('\r\n') + '\r\n';

    let socket = SMTP.secure
      ? tls.connect(SMTP.port, SMTP.host, { servername: SMTP.host })
      : net.connect(SMTP.port, SMTP.host);
    let buffer = '';
    let step = 0;
    let upgraded = SMTP.secure;

    const steps = () => {
      const seq = [];
      seq.push({ expect: 220, send: 'EHLO noname.local' });
      if (!upgraded) seq.push({ expect: 250, send: 'STARTTLS', upgrade: true });
      seq.push({ expect: 250, send: 'EHLO noname.local' });
      seq.push({ expect: 250, send: 'AUTH LOGIN' });
      seq.push({ expect: 334, send: Buffer.from(SMTP.user).toString('base64') });
      seq.push({ expect: 334, send: Buffer.from(SMTP.pass).toString('base64') });
      seq.push({ expect: 235, send: 'MAIL FROM:<' + SMTP.from + '>' });
      seq.push({ expect: 250, send: 'RCPT TO:<' + to + '>' });
      seq.push({ expect: 250, send: 'DATA' });
      seq.push({ expect: 354, send: message.replace(/\r\n\./g, '\r\n..') + '.' });
      seq.push({ expect: 250, send: 'QUIT', done: true });
      return seq;
    };
    let seq = steps();

    function fail(err) { try { socket.destroy(); } catch (_) {} reject(err); }
    socket.setTimeout(20000, () => fail(new Error('SMTP timeout')));
    socket.on('error', fail);

    function onData(chunk) {
      buffer += chunk.toString('utf8');
      const lines = buffer.split('\r\n');
      buffer = lines.pop();
      for (const line of lines) {
        if (!/^\d{3}[ -]/.test(line)) continue;
        if (line[3] === '-') continue;
        const code = parseInt(line.slice(0, 3), 10);
        const current = seq[step];
        if (!current) return;
        if (code !== current.expect) {
          return fail(new Error('SMTP رد غير متوقع ' + code + ': ' + line));
        }
        if (current.upgrade) {
          socket.removeListener('data', onData);
          const plain = socket;
          socket = tls.connect({ socket: plain, servername: SMTP.host }, () => {
            upgraded = true;
            step++;
            socket.on('data', onData);
            socket.on('error', fail);
            socket.write(seq[step].send + '\r\n');
          });
          return;
        }
        if (current.done) { socket.end(); return resolve(true); }
        step++;
        socket.write(seq[step].send + '\r\n');
      }
    }
    socket.on('data', onData);
  });
}

async function sendCodeEmail(email, code) {
  const subject = 'كود الدخول إلى No Name: ' + code;
  const body = 'كود الدخول إلى No Name هو: ' + code + '\n\n' +
    'حط الكود في البرنامج عشان تنشئ حسابك وتدخل.\n' +
    'الكود ينتهي بعد 10 دقائق. إذا ما طلبته، تجاهل هذا البريد.';
  if (!smtpReady) {
    console.log('[وضع تطوير - لم يُرسل بريد] كود ' + email + ' هو: ' + code);
    return false;
  }
  await smtpSend(email, subject, body);
  return true;
}

// ---------- ردود وقراءة الطلبات ----------
const CORS_HEADERS = {
  'Access-Control-Allow-Origin': '*',
  'Access-Control-Allow-Headers': 'Content-Type, Authorization, Range, X-Video-Title, X-Video-Privacy, X-File-Name',
  'Access-Control-Allow-Methods': 'GET, POST, PUT, DELETE, OPTIONS',
  'Access-Control-Expose-Headers': 'Content-Range, Accept-Ranges, Content-Length'
};
const SECURITY_HEADERS = {
  'X-Content-Type-Options': 'nosniff',
  'X-Frame-Options': 'DENY',
  'Referrer-Policy': 'no-referrer',
  'Cache-Control': 'no-store'
};
function sendJson(res, status, obj) {
  const body = Buffer.from(JSON.stringify(obj), 'utf8');
  const accept = String((res.req && res.req.headers['accept-encoding']) || '');
  if (body.length > 1024 && /\bgzip\b/.test(accept)) {
    zlib.gzip(body, (err, gz) => {
      if (err) {
        res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8',
          'Content-Length': body.length, ...CORS_HEADERS, ...SECURITY_HEADERS });
        return res.end(body);
      }
      res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8',
        'Content-Encoding': 'gzip', 'Content-Length': gz.length, 'Vary': 'Accept-Encoding',
        ...CORS_HEADERS, ...SECURITY_HEADERS });
      res.end(gz);
    });
    return;
  }
  res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8',
    'Content-Length': body.length, ...CORS_HEADERS, ...SECURITY_HEADERS });
  res.end(body);
}

// حد بسيط لمحاولات الدخول/التسجيل من نفس العنوان ضد التخمين
const authAttempts = new Map(); // ip -> [timestamps]
function authRateLimited(req) {
  const ip = String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '')
    .split(',')[0].trim();
  const now = Date.now();
  const list = (authAttempts.get(ip) || []).filter(t => now - t < 10 * 60 * 1000);
  list.push(now);
  authAttempts.set(ip, list);
  if (authAttempts.size > 5000) authAttempts.clear();
  return list.length > 60;
}

// تنظيف دوري: إشارات ودعوات واتصالات قديمة ما عاد لها فايدة
function pruneOldData() {
  const now = Date.now();
  const day = 24 * 60 * 60 * 1000;
  const before = db.signals.length + db.invites.length + db.calls.length;
  db.signals = db.signals.filter(x => now - Date.parse(x.createdAt || 0) < day);
  db.invites = db.invites.filter(x => x.status === 'pending'
    || now - Date.parse(x.createdAt || 0) < 7 * day);
  db.calls = db.calls.filter(x => ['ringing', 'active'].includes(x.status)
    || now - Date.parse(x.createdAt || 0) < 7 * day);
  if (db.signals.length + db.invites.length + db.calls.length !== before) saveDb();
}
setInterval(pruneOldData, 60 * 60 * 1000).unref();
function fail(res, status, error, extra) {
  return sendJson(res, status, { ok: false, error, ...(extra || {}) });
}

function readJsonBody(req, maxBytes) {
  const limit = maxBytes || MAX_JSON_BYTES;
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    let tooBig = false;
    req.on('data', c => {
      size += c.length;
      if (size > limit) { tooBig = true; return; }
      chunks.push(c);
    });
    req.on('end', () => {
      if (tooBig) {
        const e = new Error('الطلب كبير زيادة'); e.status = 413; return reject(e);
      }
      const text = Buffer.concat(chunks).toString('utf8').trim();
      if (!text) return resolve({});
      try { resolve(JSON.parse(text)); }
      catch (_) { const e = new Error('JSON غير صحيح'); e.status = 400; reject(e); }
    });
    req.on('error', reject);
  });
}

// ---------- الجلسات والصلاحيات ----------
function createSession(account) {
  const token = newToken();
  db.sessions[sha256(token)] = {
    userId: account.id,
    email: account.email || null,
    expiresAt: Date.now() + SESSION_TTL_MS
  };
  account.lastLoginAt = nowIso();
  account.lastSeenAt = nowIso();
  saveDb();
  return token;
}
function accountFromRequest(req) {
  const auth = req.headers.authorization || '';
  const token = auth.startsWith('Bearer ') ? auth.slice(7).trim() : '';
  if (!token) return null;
  const session = db.sessions[sha256(token)];
  if (!session || Date.now() > session.expiresAt) return null;
  return accountById(session.userId) ||
    (session.email ? db.accounts[session.email] : null) || null;
}
function requireAuth(req, res) {
  const account = accountFromRequest(req);
  if (!account) { fail(res, 401, 'سجّل دخولك أولاً (توكن الجلسة ناقص أو منتهي)'); return null; }
  touchPresence(account); // أي طلب موثّق = نشاط، فيصير «متصل» صدقاً
  return account;
}

// ---------- أشكال البيانات اللي ترجع للعميل ----------
const ONLINE_WINDOW_MS = 2 * 60 * 1000; // متصل إذا آخر نشاط قبل دقيقتين
let lastPresenceSave = 0;
function touchPresence(account) {
  if (!account) return;
  account.lastSeenAt = nowIso();
  const now = Date.now();
  if (now - lastPresenceSave > 30000) { // حفظ متباعد عشان ما نضغط القرص
    lastPresenceSave = now;
    try { saveDb(); } catch (_) {}
  }
}
function isOnline(account) {
  const t = Date.parse(account && account.lastSeenAt || '');
  return !!t && (Date.now() - t) < ONLINE_WINDOW_MS;
}
function effectiveStatus(account) {
  const manual = String(account.status || '').trim();
  if (!isOnline(account)) return 'غير متصل';
  if (!manual || manual === 'offline' || manual === 'online' || manual === 'غير متصل') return 'متصل';
  return manual; // مشغول / لا تزعج / يلعب الآن تبقى كما اختارها وهو متصل
}
function miniUser(account) {
  if (!account) return null;
  return {
    id: account.id, displayName: account.displayName, name: account.displayName,
    photo: account.photo || '', avatar: account.photo || '', avatarUrl: account.photo || '',
    game: account.game || '', status: effectiveStatus(account),
    online: isOnline(account), lastSeenAt: account.lastSeenAt || null
  };
}
function publicUser(account, viewer) {
  const isSelf = !!(viewer && viewer.id === account.id);
  return {
    ...miniUser(account),
    gamerId: account.id,
    bio: account.bio || '',
    age: (account.hideAge && !isSelf) ? null : (account.age === undefined ? null : account.age),
    hideAge: !!account.hideAge,
    visibleInSearch: account.visibleInSearch !== false,
    createdAt: account.createdAt,
    friendCount: (account.friends || []).length,
    followerCount: (account.friendRequestsIn || []).length + (account.friends || []).length,
    followingCount: (account.friendRequestsOut || []).length + (account.friends || []).length,
    postCount: Object.values(db.videos).filter(v => v.ownerId === account.id && v.privacy === 'public').length,
    roomCount: Object.values(db.rooms).filter(r => r.ownerId === account.id || (r.members || []).includes(account.id)).length,
    isSelf,
    isFriend: !!(viewer && !isSelf && (viewer.friends || []).includes(account.id)),
    friendRequestSent: !!(viewer && !isSelf && (viewer.friendRequestsOut || []).includes(account.id)),
    friendRequestReceived: !!(viewer && !isSelf && (viewer.friendRequestsIn || []).includes(account.id))
  };
}
function selfUser(account) {
  return {
    ...publicUser(account, account),
    email: account.email || null,
    phone: account.phone || null,
    identifier: account.identifier || account.email || account.phone || null,
    friends: [...(account.friends || [])],
    friendCount: (account.friends || []).length,
    friendRequestCount: (account.friendRequestsIn || []).length,
    lastLoginAt: account.lastLoginAt || null
  };
}
function commentView(c) {
  const owner = accountById(c.userId);
  return { id: c.id, userId: c.userId, name: owner ? owner.displayName : (c.name || 'لاعب'),
    owner: miniUser(owner), text: c.text, createdAt: c.createdAt };
}
function videoView(video, viewer) {
  const owner = accountById(video.ownerId);
  const likes = Array.isArray(video.likes) ? video.likes : [];
  const comments = Array.isArray(video.comments) ? video.comments : [];
  return {
    id: video.id,
    title: video.title,
    mediaType: video.mediaType || 'video',
    likes: likes.length,
    likedByMe: !!(viewer && likes.includes(viewer.id)),
    commentCount: comments.length,
    comments: comments.slice(-100).map(commentView),
    privacy: video.privacy,
    isPublic: video.privacy === 'public',
    ownerId: video.ownerId,
    owner: miniUser(owner),
    ownerName: owner ? owner.displayName : '',
    size: video.size,
    contentType: video.contentType,
    fileUrl: '/api/videos/' + video.id + '/file',
    url: '/api/videos/' + video.id + '/file',
    isMine: !!(viewer && viewer.id === video.ownerId),
    createdAt: video.createdAt
  };
}
function canSeeVideo(video, viewer) {
  if (viewer && viewer.id === video.ownerId) return true; // صاحبه يشوفه دائماً
  if (video.privacy !== 'public') return false;
  // المخفي من البحث: منشوراته العامة ما تظهر لغيره حتى لو كانت public
  const owner = accountById(video.ownerId);
  if (owner && viewer && blockedEither(owner, viewer)) return false;
  return !owner || owner.visibleInSearch !== false;
}
const VOICE_PRESENCE_TTL_MS = 25000;
function pruneVoiceMembers(room) {
  if (!room.voiceMembers || typeof room.voiceMembers !== 'object' || Array.isArray(room.voiceMembers)) room.voiceMembers = {};
  const cutoff = Date.now() - VOICE_PRESENCE_TTL_MS;
  for (const [id, v] of Object.entries(room.voiceMembers)) {
    if (!v || Date.parse(v.lastSeenAt || '') < cutoff || !(room.members || []).includes(id)) delete room.voiceMembers[id];
  }
  return room.voiceMembers;
}
function touchVoiceMember(room, userId, muted) {
  const voice = pruneVoiceMembers(room);
  voice[userId] = { lastSeenAt: nowIso(), muted: !!muted };
  return voice;
}
function roomView(room, viewer) {
  const owner = accountById(room.ownerId);
  const members = (room.members || []).map(id => miniUser(accountById(id))).filter(Boolean);
  const voice = pruneVoiceMembers(room);
  const voiceMembers = Object.keys(voice).map(id => {
    const u = miniUser(accountById(id));
    return u ? { ...u, muted: !!voice[id].muted, voiceLastSeenAt: voice[id].lastSeenAt } : null;
  }).filter(Boolean);
  return {
    id: room.id,
    name: room.name,
    game: room.game || '',
    ownerId: room.ownerId,
    owner: miniUser(owner),
    ownerName: owner ? owner.displayName : '',
    hasPin: !!room.pinHash,
    members,                       // الموجودون في الغرفة الآن
    memberIds: members.map(m => m.id),
    voiceMembers,                  // المنضمون بالصوت فعلاً (حضور حديث)
    voiceMemberIds: voiceMembers.map(m => m.id),
    voiceMemberCount: voiceMembers.length,
    memberCount: members.length,
    isMember: !!(viewer && (room.members || []).includes(viewer.id)),
    isOwner: !!(viewer && viewer.id === room.ownerId),
    createdAt: room.createdAt
  };
}
function messageView(m, viewerId) {
  const reactions = {};
  for (const e of Object.values(m.reactions || {})) reactions[e] = (reactions[e] || 0) + 1;
  const view = {
    id: m.id, fromUserId: m.fromUserId, toUserId: m.toUserId,
    text: m.deleted ? '' : m.text, type: m.type || 'text',
    durationMs: m.deleted ? 0 : (m.durationMs || 0),
    createdAt: m.createdAt, readAt: m.readAt || null,
    deleted: !!m.deleted, editedAt: m.deleted ? null : (m.editedAt || null),
    replyTo: (!m.deleted && m.replyTo) ? { ...m.replyTo } : null, reactions,
    myReaction: viewerId && m.reactions ? (m.reactions[viewerId] || '') : ''
  };
  if (view.type === 'voice' && !m.deleted) view.fileUrl = '/api/messages/voice/' + m.id + '/file';
  return view;
}
function matchesQuery(q, values) {
  if (!q) return true;
  const needle = q.toLowerCase();
  return values.some(v => String(v || '').toLowerCase().includes(needle));
}

// ---------- الحسابات: بريد/جوال + كلمة مرور ----------
function parseIdentity(body) {
  let email = cleanText(body.email, 200).toLowerCase() || null;
  let phone = body.phone ? normalizePhone(body.phone) : null;
  const identifier = cleanText(body.identifier || body.login || body.username, 200);
  if (identifier) {
    if (identifier.includes('@')) email = email || identifier.toLowerCase();
    else phone = phone || normalizePhone(identifier);
  }
  if (!email && !phone) return { error: 'اكتب بريدك الإلكتروني أو رقم جوالك' };
  if (email && !validEmail(email)) return { error: 'البريد الإلكتروني غير صحيح، تأكد منه' };
  if (phone && !validPhone(phone)) return { error: 'رقم الجوال غير صحيح، تأكد منه' };
  return { email, phone, key: email || phone };
}
function findByIdentity(identity) {
  return allAccounts().find(a =>
    (identity.email && a.email === identity.email) ||
    (identity.phone && a.phone === identity.phone)) || null;
}


// الاسم لشخص واحد فقط: مقارنة بعد توحيد الحروف العربية والمسافات
function normalizeName(name) {
  return String(name || '').trim().replace(/\s+/g, ' ').toLowerCase()
    .replace(/[أإآ]/g, 'ا').replace(/ة/g, 'ه').replace(/ى/g, 'ي')
    .replace(/[\u064B-\u0652]/g, '');
}
function nameTaken(name, exceptId) {
  const n = normalizeName(name);
  if (!n) return false;
  return allAccounts().some(a => a.id !== exceptId && normalizeName(a.displayName) === n);
}
function uniqueNameOrFail(res, name, exceptId) {
  if (!nameTaken(name, exceptId)) return true;
  fail(res, 409, 'هذا الاسم مأخوذ من شخص ثانٍ، غيّر الاسم شوي (مثلاً أضف رقماً أو حرفاً) وجرّب مرة ثانية',
    { code: 'name_taken', suggestion: name + ' ' + (1 + Math.floor(Math.random() * 99)) });
  return false;
}

async function handleRegister(req, res) {
  const body = await readJsonBody(req);
  const identity = parseIdentity(body);
  if (identity.error) return fail(res, 400, identity.error);
  const password = body.password === undefined || body.password === null ? '' : String(body.password);
  if (password.length < 6) return fail(res, 400, 'كلمة المرور لازم تكون 6 حروف أو أكثر');
  if (password.length > 128) return fail(res, 400, 'كلمة المرور طويلة زيادة');
  if (findByIdentity(identity) || db.accounts[identity.key]) {
    return fail(res, 409, 'هذا البريد/الجوال مسجل من قبل، سجّل دخولك');
  }
  const displayName = cleanText(body.displayName || body.name, 50) ||
    (identity.email ? identity.email.split('@')[0] : 'لاعب ' + identity.phone.slice(-4));
  if (!uniqueNameOrFail(res, displayName, null)) return;
  const account = {
    id: newNumericId(),
    email: identity.email, phone: identity.phone, identifier: identity.key,
    passwordHash: hashSecret(password),
    displayName, name: displayName,
    photo: cleanText(body.photo || body.avatarUrl || body.avatar, 200000),
    bio: '', game: cleanText(body.game, 50), status: 'offline',
    age: null, hideAge: false,
    visibleInSearch: body.visibleInSearch !== false,
    friends: [], blocked: [], friendRequestsIn: [], friendRequestsOut: [],
    createdAt: nowIso(), lastLoginAt: null
  };
  account.gamerId = account.id;
  account.avatarUrl = account.photo;
  db.accounts[identity.key] = account;
  const token = createSession(account); // يحفظ البيانات أيضاً
  return sendJson(res, 201, { ok: true, isNew: true, token, user: selfUser(account) });
}

async function handleLogin(req, res) {
  const body = await readJsonBody(req);
  const identity = parseIdentity(body);
  if (identity.error) return fail(res, 400, identity.error);
  const password = body.password === undefined || body.password === null ? '' : String(body.password);
  const account = findByIdentity(identity) || db.accounts[identity.key] || null;
  if (!account || !account.passwordHash || !verifySecret(password, account.passwordHash)) {
    return fail(res, 401, 'البريد/الجوال أو كلمة المرور غلط');
  }
  const token = createSession(account);
  return sendJson(res, 200, { ok: true, isNew: false, token, user: selfUser(account) });
}

// ---------- الحسابات: كود البريد (الطريقة القديمة، تبقى شغالة) ----------
async function handleRequestCode(req, res) {
  const { email: raw } = await readJsonBody(req);
  const email = String(raw || '').trim().toLowerCase();
  if (!validEmail(email)) {
    return fail(res, 400, 'البريد الإلكتروني غير صحيح، تأكد منه');
  }
  const now = Date.now();
  const prev = pendingCodes.get(email);
  if (prev && now - prev.lastSentAt < RESEND_WAIT_MS) {
    const wait = Math.ceil((RESEND_WAIT_MS - (now - prev.lastSentAt)) / 1000);
    return fail(res, 429, 'انتظر ' + wait + ' ثانية قبل طلب كود جديد', { retryAfter: wait });
  }
  const sentThisHour = (prev ? prev.sentThisHour : []).filter(t => now - t < 60 * 60 * 1000);
  if (sentThisHour.length >= MAX_CODES_PER_HOUR) {
    return fail(res, 429, 'طلبت أكواد كثيرة، حاول بعد ساعة');
  }
  const code = String(100000 + crypto.randomInt(900000));
  pendingCodes.set(email, {
    hash: sha256(email + ':' + code),
    expiresAt: now + CODE_TTL_MS,
    attempts: 0,
    lastSentAt: now,
    sentThisHour: [...sentThisHour, now]
  });
  try {
    const sent = await sendCodeEmail(email, code);
    return sendJson(res, 200, {
      ok: true,
      message: sent ? 'أرسلنا الكود إلى بريدك' : 'وضع تطوير: الكود في سجل الخادم (لم يُرسل بريد)',
      devMode: !sent,
      expiresInMinutes: 10,
      resendAfterSeconds: 60
    });
  } catch (e) {
    console.error('فشل إرسال البريد:', e.message);
    pendingCodes.delete(email);
    return fail(res, 502, 'ما قدرنا نرسل الكود للبريد، حاول مرة ثانية');
  }
}

async function handleVerifyCode(req, res) {
  const body = await readJsonBody(req);
  const email = String(body.email || '').trim().toLowerCase();
  const code = String(body.code || '').trim();
  if (!validEmail(email) || !/^\d{6}$/.test(code)) {
    return fail(res, 400, 'اكتب بريدك والكود المكون من 6 أرقام');
  }
  const pending = pendingCodes.get(email);
  if (!pending) return fail(res, 400, 'اطلب كوداً جديداً أولاً');
  if (Date.now() > pending.expiresAt) {
    pendingCodes.delete(email);
    return fail(res, 400, 'انتهى الكود، اطلب كوداً جديداً');
  }
  if (pending.attempts >= MAX_CODE_ATTEMPTS) {
    pendingCodes.delete(email);
    return fail(res, 429, 'محاولات كثيرة غلط، اطلب كوداً جديداً');
  }
  if (sha256(email + ':' + code) !== pending.hash) {
    pending.attempts++;
    const left = MAX_CODE_ATTEMPTS - pending.attempts;
    return fail(res, 401, 'الكود غلط، باقي لك ' + left + ' محاولات');
  }
  pendingCodes.delete(email);

  let account = db.accounts[email] || findByIdentity({ email, phone: null });
  const isNew = !account;
  if (isNew && !uniqueNameOrFail(res,
      cleanText(body.displayName || body.name, 50) || email.split('@')[0], null)) return;
  if (isNew) {
    account = {
      email, phone: null, identifier: email, passwordHash: null,
      displayName: cleanText(body.displayName || body.name, 50) || email.split('@')[0],
      photo: '', avatarUrl: '',
      bio: '', game: '', status: 'offline', age: null, hideAge: false,
      visibleInSearch: true, friends: [], blocked: [], friendRequestsIn: [], friendRequestsOut: [],
      createdAt: nowIso(), lastLoginAt: null
    };
    account.id = newNumericId();
    account.name = account.displayName;
    account.gamerId = account.id;
    db.accounts[email] = account;
  } else {
    ensureAccountFields(account, email);
  }
  const token = createSession(account);
  return sendJson(res, 200, { ok: true, isNew, token, user: selfUser(account) });
}

function handleMe(req, res) {
  const account = requireAuth(req, res);
  if (!account) return;
  return sendJson(res, 200, { ok: true, user: selfUser(account) });
}

// ---------- الملف الشخصي والمستخدمون ----------
function handleGetProfile(req, res) {
  const account = requireAuth(req, res);
  if (!account) return;
  return sendJson(res, 200, { ok: true, user: selfUser(account), profile: selfUser(account) });
}

async function handleUpdateProfile(req, res) {
  const account = requireAuth(req, res);
  if (!account) return;
  const body = await readJsonBody(req);
  if (body.displayName !== undefined || body.name !== undefined) {
    const name = cleanText(body.displayName !== undefined ? body.displayName : body.name, 50);
    if (!name) return fail(res, 400, 'الاسم ما يكون فاضي');
    if (!uniqueNameOrFail(res, name, account.id)) return;
    account.displayName = name; account.name = name;
  }
  if (body.bio !== undefined) account.bio = cleanText(body.bio, 300);
  if (body.game !== undefined) account.game = cleanText(body.game, 50);
  if (body.status !== undefined) account.status = cleanText(body.status, 50);
  if (body.age !== undefined) {
    if (body.age === null || body.age === '') account.age = null;
    else {
      const age = Number(body.age);
      if (!Number.isInteger(age) || age < 5 || age > 120) return fail(res, 400, 'العمر غير صحيح');
      account.age = age;
    }
  }
  if (body.hideAge !== undefined) account.hideAge = !!body.hideAge;
  if (body.showAge !== undefined) account.hideAge = !body.showAge;
  // الخصوصية: false = مخفي من البحث والمقترحين، ومنشوراته العامة ما تظهر لغيره
  if (body.visibleInSearch !== undefined) account.visibleInSearch = !!body.visibleInSearch;
  if (body.visible_in_search !== undefined) account.visibleInSearch = !!body.visible_in_search;
  const photoValue = body.photo !== undefined ? body.photo
    : (body.avatarUrl !== undefined ? body.avatarUrl : body.avatar);
  if (photoValue !== undefined) {
    const photo = String(photoValue || '').trim();
    if (photo.length > 200000) return fail(res, 400, 'الصورة كبيرة زيادة، اختر صورة أصغر');
    const validPhoto = photo === '' || /^https?:\/\//i.test(photo) ||
      /^data:image\/(jpeg|jpg|png|webp);base64,[A-Za-z0-9+/=\s]+$/i.test(photo);
    if (!validPhoto) return fail(res, 400, 'صيغة صورة البروفايل غير مدعومة، اختر صورة من الجوال');
    account.photo = photo;
    account.avatarUrl = account.photo;
  }
  saveDb();
  return sendJson(res, 200, { ok: true, user: selfUser(account), profile: selfUser(account) });
}

function handleSearchUsers(req, res, url) {
  const viewer = requireAuth(req, res);
  if (!viewer) return;
  const q = cleanText(url.searchParams.get('q'), 100);
  const users = allAccounts()
    .filter(a => a.id !== viewer.id)
    .filter(a => a.visibleInSearch !== false && !blockedEither(a, viewer)) // المخفي والمحظور ما يظهر
    .filter(a => matchesQuery(q, [a.displayName, a.id, a.game]))
    .sort((a, b) => (b.id === q) - (a.id === q) || a.displayName.localeCompare(b.displayName))
    .slice(0, 50)
    .map(a => publicUser(a, viewer));
  return sendJson(res, 200, { ok: true, users });
}

// «ناس في البرنامج / مقترحون»: كل المسجلين الظاهرين بدون بحث، الأحدث أولاً
// (زي إنستقرام: أي واحد يسجل يطلع للباقين). الأصدقاء الحاليون يظهرون مع isFriend=true
// عشان العميل يقدر يخفي زر الإضافة عنهم إن بغى.
function handleSuggestedUsers(req, res, url) {
  const viewer = requireAuth(req, res);
  if (!viewer) return;
  let limit = parseInt(url.searchParams.get('limit') || '100', 10);
  if (!Number.isFinite(limit) || limit < 1) limit = 100;
  limit = Math.min(limit, 100);
  const users = allAccounts()
    .filter(a => a.id !== viewer.id)
    .filter(a => a.visibleInSearch !== false && !blockedEither(a, viewer))
    .sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)) ||
      String(b.id).localeCompare(String(a.id)))
    .slice(0, limit)
    .map(a => publicUser(a, viewer)); // فيها الصورة والاسم والحالة واللعبة
  return sendJson(res, 200, { ok: true, users, suggested: users });
}

function handleGetUser(req, res, userId) {
  const viewer = requireAuth(req, res);
  if (!viewer) return;
  const account = accountById(userId);
  if (!account) return fail(res, 404, 'الشخص غير موجود');
  // المخفي: صفحته ما تنفتح مباشرة لغير أصدقائه (الأصدقاء الحاليون يقدرون يشوفون ملفه،
  // لكن منشوراته العامة تبقى مخفية عنهم بعد — انظر canSeeVideo)
  if (blockedEither(account, viewer) && viewer.id !== account.id) return fail(res, 404, 'الشخص غير موجود');
  const isFriend = (viewer.friends || []).includes(account.id);
  if (account.visibleInSearch === false && viewer.id !== account.id && !isFriend) {
    return fail(res, 404, 'الشخص غير موجود');
  }
  const videos = Object.values(db.videos)
    .filter(v => v.ownerId === account.id && v.privacy === 'public' && canSeeVideo(v, viewer))
    .sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)))
    .map(v => videoView(v, viewer));
  return sendJson(res, 200, { ok: true, user: publicUser(account, viewer), videos });
}

// ---------- الأصدقاء ----------
function resolveTargetUser(body, idFromPath, viewer) {
  const rawId = idFromPath || body.userId || body.friendId || body.id || body.toUserId;
  if (rawId) return { account: accountById(String(rawId).trim()) };
  const name = cleanText(body.name || body.displayName, 100);
  if (!name) return { error: 'اكتب أيدي الشخص أو اسمه', status: 400 };
  const lower = name.toLowerCase();
  // البحث بالاسم ما يوصل للمخفيين (إلا صديق حالي، عشان يقدر يحذفه بالاسم)
  const pool = allAccounts().filter(a => a.visibleInSearch !== false ||
    (viewer && (viewer.friends || []).includes(a.id)));
  let found = pool.filter(a => a.displayName.toLowerCase() === lower);
  if (!found.length) found = pool.filter(a => a.displayName.toLowerCase().includes(lower));
  if (!found.length) return { account: null };
  if (found.length > 1) {
    return { error: 'في أكثر من شخص بهذا الاسم، اختر بالأيدي', status: 409, candidates: found.slice(0, 20).map(a => publicUser(a, null)) };
  }
  return { account: found[0] };
}

function ensureRequestFields(account) {
  if (!Array.isArray(account.friends)) account.friends = [];
  if (!Array.isArray(account.friendRequestsIn)) account.friendRequestsIn = [];
  if (!Array.isArray(account.friendRequestsOut)) account.friendRequestsOut = [];
}
function clearFriendRequest(a, b) {
  ensureRequestFields(a); ensureRequestFields(b);
  a.friendRequestsOut = a.friendRequestsOut.filter(id => id !== b.id);
  a.friendRequestsIn = a.friendRequestsIn.filter(id => id !== b.id);
  b.friendRequestsOut = b.friendRequestsOut.filter(id => id !== a.id);
  b.friendRequestsIn = b.friendRequestsIn.filter(id => id !== a.id);
}
function makeFriends(a, b) {
  clearFriendRequest(a, b);
  if (!a.friends.includes(b.id)) a.friends.push(b.id);
  if (!b.friends.includes(a.id)) b.friends.push(a.id);
}
function requestLists(me) {
  ensureRequestFields(me);
  const mapIds = ids => ids.map(id => accountById(id)).filter(Boolean)
    .map(a => publicUser(a, me));
  return { incoming: mapIds(me.friendRequestsIn), outgoing: mapIds(me.friendRequestsOut) };
}
// الإضافة ترسل طلب صداقة زي إنستقرام، ولا تصير صداقة إلا بعد قبول الطرف الثاني
async function handleAddFriend(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const target = resolveTargetUser(body, null, me);
  if (target.error) return fail(res, target.status || 400, target.error, { candidates: target.candidates });
  if (!target.account) return fail(res, 404, 'الشخص غير موجود');
  if (target.account.id === me.id) return fail(res, 400, 'ما تقدر تضيف نفسك');
  if (blockedEither(me, target.account)) return fail(res, 403, 'ما تقدر تضيف هذا الشخص');
  ensureRequestFields(me); ensureRequestFields(target.account);
  if (me.friends.includes(target.account.id)) {
    return sendJson(res, 200, { ok: true, status: 'friends', friend: publicUser(target.account, me), friends: friendList(me), requests: requestLists(me) });
  }
  // إذا كان هو مرسلاً لك طلباً من قبل، إضافتك له تعني القبول
  if (me.friendRequestsIn.includes(target.account.id)) {
    makeFriends(me, target.account);
    saveDb();
    return sendJson(res, 200, { ok: true, status: 'accepted', friend: publicUser(target.account, me), friends: friendList(me), requests: requestLists(me) });
  }
  if (!me.friendRequestsOut.includes(target.account.id)) me.friendRequestsOut.push(target.account.id);
  if (!target.account.friendRequestsIn.includes(me.id)) target.account.friendRequestsIn.push(me.id);
  saveDb();
  return sendJson(res, 200, { ok: true, status: 'pending', pending: true,
    user: publicUser(target.account, me), friend: publicUser(target.account, me),
    friends: friendList(me), requests: requestLists(me) });
}
function handleListFriendRequests(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const lists = requestLists(me);
  return sendJson(res, 200, { ok: true, incoming: lists.incoming, outgoing: lists.outgoing,
    requests: lists, count: lists.incoming.length });
}
async function handleFriendRequestAction(req, res, action) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const target = resolveTargetUser(body, null, me);
  if (target.error) return fail(res, target.status || 400, target.error, { candidates: target.candidates });
  if (!target.account) return fail(res, 404, 'الشخص غير موجود');
  ensureRequestFields(me); ensureRequestFields(target.account);
  if (action === 'accept') {
    if (!me.friendRequestsIn.includes(target.account.id) && !me.friends.includes(target.account.id)) {
      return fail(res, 404, 'ما فيه طلب صداقة من هذا الشخص');
    }
    makeFriends(me, target.account);
  } else {
    clearFriendRequest(me, target.account); // رفض الوارد أو إلغاء الصادر
  }
  saveDb();
  return sendJson(res, 200, { ok: true, status: action === 'accept' ? 'accepted' : 'rejected',
    user: publicUser(target.account, me), friends: friendList(me), requests: requestLists(me) });
}
function friendList(me) {
  return (me.friends || []).map(id => accountById(id)).filter(Boolean).map(a => publicUser(a, me));
}
function handleListFriends(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  return sendJson(res, 200, { ok: true, friends: friendList(me) });
}
async function handleRemoveFriend(req, res, idFromPath) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = idFromPath ? {} : await readJsonBody(req);
  const target = resolveTargetUser(body, idFromPath, me);
  if (target.error) return fail(res, target.status || 400, target.error, { candidates: target.candidates });
  if (!target.account) return fail(res, 404, 'الشخص غير موجود');
  me.friends = (me.friends || []).filter(id => id !== target.account.id);
  target.account.friends = (target.account.friends || []).filter(id => id !== me.id);
  clearFriendRequest(me, target.account);
  saveDb();
  return sendJson(res, 200, { ok: true, removedId: target.account.id, friends: friendList(me) });
}

// ---------- الحظر (متزامن عبر الخادم) ----------
function blockedList(me){ return (me.blocked||[]).map(id=>accountById(id)).filter(Boolean).map(a=>publicUser(a,me)); }
async function handleBlock(req,res,unblock){
  const me=requireAuth(req,res); if(!me) return;
  const body=await readJsonBody(req);
  const target=resolveTargetUser(body,null,me);
  if(target.error) return fail(res,target.status||400,target.error);
  if(!target.account) return fail(res,404,'الشخص غير موجود');
  if(target.account.id===me.id) return fail(res,400,'ما تقدر تحظر نفسك');
  if(!Array.isArray(me.blocked)) me.blocked=[];
  if(unblock){ me.blocked=me.blocked.filter(id=>id!==target.account.id); }
  else {
    if(!me.blocked.includes(target.account.id)) me.blocked.push(target.account.id);
    // الحظر يلغي الصداقة والطلبات بين الطرفين
    me.friends=(me.friends||[]).filter(id=>id!==target.account.id);
    target.account.friends=(target.account.friends||[]).filter(id=>id!==me.id);
    clearFriendRequest(me,target.account);
  }
  saveDb();
  return sendJson(res,200,{ok:true,blocked:!unblock,blockedUsers:blockedList(me),friends:friendList(me)});
}
function handleListBlocked(req,res){ const me=requireAuth(req,res); if(!me) return; return sendJson(res,200,{ok:true,blockedUsers:blockedList(me)}); }

// ---------- الغرف الصوتية ----------
async function handleCreateRoom(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const name = cleanText(body.name, 80);
  if (!name) return fail(res, 400, 'اكتب اسم الغرفة');
  const pin = body.pin === undefined || body.pin === null ? '' : String(body.pin).trim();
  if (pin.length > 32) return fail(res, 400, 'الرقم السري طويل زيادة');
  const room = {
    id: newId('r'),
    name,
    game: cleanText(body.game, 50),
    ownerId: me.id,
    pinHash: pin ? hashSecret(pin) : null, // الرقم السري ما ينحفظ بنصه أبداً
    members: [me.id], voiceMembers: {},
    createdAt: nowIso()
  };
  db.rooms[room.id] = room;
  saveDb();
  return sendJson(res, 201, { ok: true, room: roomView(room, me) });
}
function handleSearchRooms(req, res, url) {
  const viewer = requireAuth(req, res);
  if (!viewer) return;
  const q = cleanText(url.searchParams.get('q'), 100);
  const rooms = Object.values(db.rooms)
    .filter(room => {
      const owner = accountById(room.ownerId);
      return matchesQuery(q, [room.name, room.game, room.id, owner && owner.displayName, room.ownerId]);
    })
    .sort((a, b) => (b.members || []).length - (a.members || []).length ||
      String(b.createdAt).localeCompare(String(a.createdAt)))
    .slice(0, 100)
    .map(room => roomView(room, viewer));
  return sendJson(res, 200, { ok: true, rooms });
}
function handleGetRoom(req, res, roomId) {
  const viewer = requireAuth(req, res);
  if (!viewer) return;
  const room = db.rooms[roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  return sendJson(res, 200, { ok: true, room: roomView(room, viewer) });
}
async function handleJoinRoom(req, res, roomId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const room = db.rooms[roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  const body = await readJsonBody(req);
  if (room.pinHash) {
    const pin = body.pin === undefined || body.pin === null ? '' : String(body.pin).trim();
    if (!pin || !verifySecret(pin, room.pinHash)) {
      return fail(res, 401, 'الرقم السري غلط');
    }
  }
  room.members = room.members || [];
  if (!room.members.includes(me.id)) room.members.push(me.id);
  saveDb();
  return sendJson(res, 200, { ok: true, room: roomView(room, me) });
}
async function handleLeaveRoom(req, res, roomId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const room = db.rooms[roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  await readJsonBody(req).catch(() => ({})); // الجسم اختياري هنا
  room.members = (room.members || []).filter(id => id !== me.id);
  if (room.voiceMembers) delete room.voiceMembers[me.id];
  saveDb();
  return sendJson(res, 200, { ok: true, room: roomView(room, me) });
}
async function handleRoomVoicePresence(req, res, roomId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const room = db.rooms[roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  if (!(room.members || []).includes(me.id)) return fail(res, 403, 'لازم تدخل الغرفة أولاً');
  const body = await readJsonBody(req).catch(() => ({}));
  const action = String(body.action || 'join');
  if (action === 'leave') {
    pruneVoiceMembers(room);
    delete room.voiceMembers[me.id];
  } else if (action === 'join' || action === 'heartbeat') {
    touchVoiceMember(room, me.id, !!body.muted);
  } else return fail(res, 400, 'إجراء صوت غير صحيح');
  saveDb();
  return sendJson(res, 200, { ok: true, room: roomView(room, me) });
}
function handleDeleteRoom(req, res, roomId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const room = db.rooms[roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  if (room.ownerId !== me.id) return fail(res, 403, 'صاحب الغرفة بس يقدر يحذفها');
  delete db.rooms[roomId];
  saveDb();
  return sendJson(res, 200, { ok: true, deletedId: roomId });
}


// ---------- كتابة الغرفة والتصويت (متزامنة بين الجوالين) ----------
function roomMemberOrFail(req,res,roomId){
  const me=requireAuth(req,res); if(!me) return null;
  const room=db.rooms[roomId];
  if(!room){ fail(res,404,'الغرفة غير موجودة'); return null; }
  if(!(room.members||[]).includes(me.id)){ fail(res,403,'لازم تدخل الغرفة أولاً'); return null; }
  return {me,room};
}
function roomMessageView(m){
  const sender=accountById(m.senderId);
  return {id:m.id,roomId:m.roomId,sender:m.senderId,senderId:m.senderId,
    senderName:sender?sender.displayName:(m.senderName||'لاعب'),
    text:m.text,type:m.type||'text',time:m.time,createdAt:m.createdAt};
}
async function handleRoomMessages(req,res,roomId){
  const ctx=roomMemberOrFail(req,res,roomId); if(!ctx) return;
  if(req.method==='GET'){
    const msgs=db.roomMessages.filter(m=>m.roomId===roomId).slice(-100).map(roomMessageView);
    return sendJson(res,200,{ok:true,messages:msgs});
  }
  const body=await readJsonBody(req);
  const type=['text','sticker'].includes(String(body.type||'text'))?String(body.type||'text'):'text';
  const text=cleanText(body.text, type==='sticker'?16:1000);
  if(!text) return fail(res,400,'اكتب رسالة أولاً');
  const msg={id:newId('rm'),roomId,senderId:ctx.me.id,senderName:ctx.me.displayName,
    text,type,time:Date.now(),createdAt:nowIso()};
  db.roomMessages.push(msg);
  const mine=db.roomMessages.filter(m=>m.roomId===roomId);
  if(mine.length>500){
    const drop=new Set(mine.slice(0,mine.length-500).map(m=>m.id));
    db.roomMessages=db.roomMessages.filter(m=>!drop.has(m.id));
  }
  saveDb();
  return sendJson(res,201,{ok:true,message:roomMessageView(msg)});
}
function roomPollView(poll){
  if(!poll) return null;
  const creator=accountById(poll.creatorId);
  return {id:poll.id,roomId:poll.roomId,question:poll.question,options:poll.options,
    votes:poll.votes||{},creator:poll.creatorId,creatorId:poll.creatorId,
    creatorName:creator?creator.displayName:(poll.creatorName||'لاعب'),
    time:poll.time,createdAt:poll.createdAt};
}
async function handleRoomPoll(req,res,roomId,action){
  const ctx=roomMemberOrFail(req,res,roomId); if(!ctx) return;
  const poll=db.roomPolls[roomId]||null;
  if(req.method==='GET') return sendJson(res,200,{ok:true,poll:roomPollView(poll)});
  const body=await readJsonBody(req).catch(()=>({}));
  if(action==='vote'){
    if(!poll) return fail(res,404,'لا يوجد تصويت الآن');
    const idx=parseInt(body.option,10);
    if(!(idx>=0&&idx<poll.options.length)) return fail(res,400,'خيار غير صحيح');
    poll.votes=poll.votes||{}; poll.votes[ctx.me.id]=idx; saveDb();
    return sendJson(res,200,{ok:true,poll:roomPollView(poll)});
  }
  if(action==='end'){
    if(!poll) return sendJson(res,200,{ok:true,poll:null});
    if(poll.creatorId!==ctx.me.id&&ctx.room.ownerId!==ctx.me.id)
      return fail(res,403,'منشئ التصويت أو صاحب الغرفة بس يقدر ينهيه');
    delete db.roomPolls[roomId]; saveDb();
    return sendJson(res,200,{ok:true,poll:null});
  }
  const question=cleanText(body.question,200);
  const options=(Array.isArray(body.options)?body.options:[])
    .map(o=>cleanText(o,80)).filter(Boolean).slice(0,3);
  if(!question||options.length<2) return fail(res,400,'اكتب السؤال وخيارين على الأقل');
  const next={id:newId('rp'),roomId,question,options,votes:{},
    creatorId:ctx.me.id,creatorName:ctx.me.displayName,time:Date.now(),createdAt:nowIso()};
  db.roomPolls[roomId]=next; saveDb();
  return sendJson(res,201,{ok:true,poll:roomPollView(next)});
}

// ---------- منشورات الفيديو ----------
// الرفع: جسم الطلب هو ملف الفيديو نفسه (raw body) بدون multipart — الأبسط لأندرويد.
// العنوان والخصوصية واسم الملف في هيدرز (العنوان واسم الملف مرمّزة URL-encoding عشان العربي).
function decodeHeaderValue(v) {
  if (!v) return '';
  // يقبل Uri.encode (%20) وURLEncoder في جافا (+ بدل المسافة)
  try { return decodeURIComponent(String(v).replace(/\+/g, ' ')); } catch (_) { return String(v); }
}
function normalizePrivacy(v) {
  const s = String(v || 'public').trim().toLowerCase();
  if (['private', 'خاص'].includes(s)) return 'private';
  if (['public', 'عام'].includes(s)) return 'public';
  return null;
}

function handleUploadVideo(req, res, url) {
  const me = requireAuth(req, res);
  if (!me) { req.resume(); return; }
  const privacy = normalizePrivacy(
    req.headers['x-video-privacy'] || url.searchParams.get('privacy') || url.searchParams.get('visibility') || 'public');
  if (!privacy) { req.resume(); return fail(res, 400, 'الخصوصية لازم تكون public أو private'); }
  const contentType = String(req.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
  const isPhoto = contentType.startsWith('image/');
  const maxBytes = isPhoto ? 8 * 1024 * 1024 : MAX_VIDEO_BYTES;
  if (contentType && !contentType.startsWith('video/') && !isPhoto && contentType !== 'application/octet-stream') {
    req.resume();
    return fail(res, 415, 'لازم ترفع فيديو أو صورة');
  }
  const declared = parseInt(req.headers['content-length'] || '0', 10);
  if (declared > maxBytes) {
    req.resume();
    return fail(res, 413, isPhoto ? 'الصورة أكبر من 8MB' : 'الفيديو أكبر من 20MB');
  }
  const fileNameHeader = decodeHeaderValue(req.headers['x-file-name'] || url.searchParams.get('fileName') || '');
  let ext = path.extname(path.basename(fileNameHeader)).toLowerCase();
  const IMAGE_EXTS = { '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg', '.png': 'image/png', '.webp': 'image/webp', '.gif': 'image/gif' };
  const allowedExts = isPhoto ? IMAGE_EXTS : VIDEO_EXTS;
  if (ext && !allowedExts[ext]) { req.resume(); return fail(res, 415, isPhoto ? 'صيغة الصورة غير مدعومة' : 'صيغة الفيديو غير مدعومة'); }
  if (!ext) {
    ext = Object.keys(allowedExts).find(e => allowedExts[e] === contentType) || (isPhoto ? '.jpg' : '.mp4');
  }
  const title = cleanText(
    decodeHeaderValue(req.headers['x-video-title'] || '') ||
    url.searchParams.get('title') ||
    path.basename(fileNameHeader, ext) || 'بدون عنوان', 200);

  const videoId = newId('v');
  const storedName = videoId + ext;
  const filePath = path.join(UPLOADS_DIR, storedName);
  const out = fs.createWriteStream(filePath);
  let size = 0;
  let rejected = false;

  req.on('data', chunk => {
    if (rejected) return;
    size += chunk.length;
    if (size > maxBytes) {
      rejected = true;
      out.destroy();
      fs.unlink(filePath, () => {});
      fail(res, 413, isPhoto ? 'الصورة أكبر من 8MB' : 'الفيديو أكبر من 20MB');
      req.resume();
      return;
    }
    if (!out.write(chunk)) { req.pause(); out.once('drain', () => req.resume()); }
  });
  req.on('end', () => {
    if (rejected) return;
    out.end(() => {
      if (size === 0) {
        fs.unlink(filePath, () => {});
        return fail(res, 400, 'ملف الفيديو فاضي');
      }
      const video = {
        id: videoId, title, privacy, mediaType: isPhoto ? 'photo' : 'video',
        ownerId: me.id, fileName: storedName,
        contentType: allowedExts[ext] || contentType || (isPhoto ? 'image/jpeg' : 'video/mp4'),
        size, likes: [], comments: [], createdAt: nowIso()
      };
      db.videos[video.id] = video;
      try { saveDb(); } catch (e) {
        delete db.videos[video.id];
        fs.unlink(filePath, () => {});
        return fail(res, 500, 'ما قدرنا نحفظ الفيديو، حاول مرة ثانية');
      }
      return sendJson(res, 201, { ok: true, video: videoView(video, me) });
    });
  });
  req.on('error', () => {
    out.destroy();
    fs.unlink(filePath, () => {});
    if (!res.headersSent) fail(res, 400, 'انقطع الرفع، حاول مرة ثانية');
  });
  out.on('error', () => {
    if (!res.headersSent) fail(res, 500, 'ما قدرنا نحفظ الفيديو، حاول مرة ثانية');
  });
}

function visibleVideos(viewer, q) {
  return Object.values(db.videos)
    .filter(v => canSeeVideo(v, viewer))
    .filter(v => {
      const owner = accountById(v.ownerId);
      return matchesQuery(q, [v.title, owner && owner.displayName, v.ownerId]);
    })
    .sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)));
}
function handleListVideos(req, res) {
  const viewer = requireAuth(req, res);
  if (!viewer) return;
  return sendJson(res, 200, { ok: true, videos: visibleVideos(viewer, '').map(v => videoView(v, viewer)) });
}
function handleSearchVideos(req, res, url) {
  const viewer = requireAuth(req, res);
  if (!viewer) return;
  const q = cleanText(url.searchParams.get('q'), 100);
  return sendJson(res, 200, { ok: true, videos: visibleVideos(viewer, q).map(v => videoView(v, viewer)) });
}
function handleGetVideo(req, res, videoId) {
  const viewer = accountFromRequest(req);
  const video = db.videos[videoId];
  if (!video) return fail(res, 404, 'الفيديو غير موجود');
  if (!canSeeVideo(video, viewer)) {
    return fail(res, viewer ? 403 : 401, 'هذا الفيديو خاص بصاحبه');
  }
  return sendJson(res, 200, { ok: true, video: videoView(video, viewer) });
}
function handleVideoFile(req, res, videoId) {
  const viewer = accountFromRequest(req);
  const video = db.videos[videoId];
  if (!video) return fail(res, 404, 'الفيديو غير موجود');
  if (!canSeeVideo(video, viewer)) {
    return fail(res, viewer ? 403 : 401, 'هذا الفيديو خاص بصاحبه');
  }
  const filePath = path.join(UPLOADS_DIR, path.basename(video.fileName || ''));
  let stat;
  try { stat = fs.statSync(filePath); } catch (_) { return fail(res, 404, 'ملف الفيديو غير موجود'); }
  const total = stat.size;
  const headers = {
    'Content-Type': video.contentType || 'video/mp4',
    'Accept-Ranges': 'bytes',
    'Content-Disposition': 'inline',
    ...CORS_HEADERS
  };
  const range = req.headers.range;
  const match = range && /^bytes=(\d*)-(\d*)$/.exec(String(range).trim());
  if (match && (match[1] !== '' || match[2] !== '')) {
    let start, end;
    if (match[1] === '') { // آخر N بايت: bytes=-500
      const suffix = parseInt(match[2], 10);
      start = Math.max(total - suffix, 0); end = total - 1;
    } else {
      start = parseInt(match[1], 10);
      end = match[2] === '' ? total - 1 : Math.min(parseInt(match[2], 10), total - 1);
    }
    if (start > end || start >= total) {
      res.writeHead(416, { 'Content-Range': 'bytes */' + total, ...CORS_HEADERS });
      return res.end();
    }
    res.writeHead(206, {
      ...headers,
      'Content-Range': 'bytes ' + start + '-' + end + '/' + total,
      'Content-Length': end - start + 1
    });
    if (req.method === 'HEAD') return res.end();
    return fs.createReadStream(filePath, { start, end }).pipe(res);
  }
  res.writeHead(200, { ...headers, 'Content-Length': total });
  if (req.method === 'HEAD') return res.end();
  return fs.createReadStream(filePath).pipe(res);
}
async function handleVideoLike(req, res, videoId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const video = db.videos[videoId];
  if (!video || !canSeeVideo(video, me)) return fail(res, 404, 'المنشور غير موجود');
  await readJsonBody(req).catch(() => ({}));
  video.likes = Array.isArray(video.likes) ? video.likes : [];
  const i = video.likes.indexOf(me.id);
  if (i >= 0) video.likes.splice(i, 1); else video.likes.push(me.id);
  saveDb();
  return sendJson(res, 200, { ok: true, video: videoView(video, me) });
}
async function handleVideoComment(req, res, videoId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const video = db.videos[videoId];
  if (!video || !canSeeVideo(video, me)) return fail(res, 404, 'المنشور غير موجود');
  const body = await readJsonBody(req);
  const text = cleanText(body.text, 500);
  if (!text) return fail(res, 400, 'اكتب التعليق أولاً');
  video.comments = Array.isArray(video.comments) ? video.comments : [];
  const comment = { id: newId('c'), userId: me.id, name: me.displayName, text, createdAt: nowIso() };
  video.comments.push(comment);
  if (video.comments.length > 500) video.comments = video.comments.slice(-500);
  saveDb();
  return sendJson(res, 201, { ok: true, comment: commentView(comment), video: videoView(video, me) });
}
function handleDeleteVideo(req, res, videoId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const video = db.videos[videoId];
  if (!video) return fail(res, 404, 'الفيديو غير موجود');
  if (video.ownerId !== me.id) return fail(res, 403, 'صاحب الفيديو بس يقدر يحذفه');
  delete db.videos[videoId];
  saveDb();
  fs.unlink(path.join(UPLOADS_DIR, path.basename(video.fileName || '')), () => {});
  return sendJson(res, 200, { ok: true, deletedId: videoId });
}


// ---------- المستودع الخاص: أرقام وصور وفيديوهات صاحب الحساب فقط ----------
// كل عنصر مربوط بـ ownerId، وأي حساب آخر لا يراه ولا يقدر يجلبه (404).
function vaultContactView(c) {
  return { id: c.id, name: c.name, phone: c.phone,
    createdAt: c.createdAt, updatedAt: c.updatedAt || c.createdAt };
}
function vaultMediaView(m) {
  return { id: m.id, type: m.type, title: m.title, fileName: m.originalName || m.title,
    contentType: m.contentType, size: m.size, createdAt: m.createdAt,
    url: '/api/vault/media/' + m.id + '/file' };
}
function myVaultContacts(me) {
  return Object.values(db.vaultContacts).filter(c => c.ownerId === me.id)
    .sort((a, b) => String(a.name).localeCompare(String(b.name), 'ar'));
}
function myVaultMedia(me) {
  return Object.values(db.vaultMedia).filter(m => m.ownerId === me.id)
    .sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)));
}
function vaultUsage(me) {
  const media = myVaultMedia(me);
  return { contacts: myVaultContacts(me).length, mediaItems: media.length,
    mediaBytes: media.reduce((sum, m) => sum + (m.size || 0), 0),
    maxContacts: MAX_VAULT_CONTACTS, maxMediaItems: MAX_VAULT_MEDIA_ITEMS,
    maxMediaBytes: MAX_VAULT_MEDIA_BYTES };
}
function cleanVaultPhone(v) {
  return cleanText(v, 32).replace(/[^\d+*#\s\-()]/g, '').trim();
}
function validVaultPhone(v) {
  const digits = String(v || '').replace(/\D/g, '');
  return digits.length >= 3 && digits.length <= 20;
}
function vaultContactKey(name, phone) {
  return String(name || '').trim().toLowerCase() + '|' +
    String(phone || '').replace(/\D/g, '');
}
function handleVaultList(req, res) {
  const me = requireAuth(req, res); if (!me) return;
  return sendJson(res, 200, { ok: true,
    contacts: myVaultContacts(me).map(vaultContactView),
    media: myVaultMedia(me).map(vaultMediaView), usage: vaultUsage(me) });
}
function handleVaultContacts(req, res, url) {
  const me = requireAuth(req, res); if (!me) return;
  const q = cleanText(url.searchParams.get('q'), 100).toLowerCase();
  const list = myVaultContacts(me).filter(c => !q ||
    c.name.toLowerCase().includes(q) || c.phone.replace(/\D/g, '').includes(q.replace(/\D/g, '') || q));
  return sendJson(res, 200, { ok: true, contacts: list.map(vaultContactView) });
}
async function handleVaultAddContact(req, res) {
  const me = requireAuth(req, res); if (!me) return;
  const body = await readJsonBody(req);
  const name = cleanText(body.name, 120);
  const phone = cleanVaultPhone(body.phone);
  if (!name) return fail(res, 400, 'اكتب اسم صاحب الرقم');
  if (!validVaultPhone(phone)) return fail(res, 400, 'اكتب رقم جوال صحيح');
  const mine = myVaultContacts(me);
  if (mine.length >= MAX_VAULT_CONTACTS)
    return fail(res, 413, 'مستودع الأرقام مليان (الحد ' + MAX_VAULT_CONTACTS + ' رقم)');
  const dup = mine.find(c => vaultContactKey(c.name, c.phone) === vaultContactKey(name, phone));
  if (dup) return sendJson(res, 200, { ok: true, contact: vaultContactView(dup), duplicate: true });
  const contact = { id: newId('vc'), ownerId: me.id, name, phone,
    createdAt: nowIso(), updatedAt: nowIso() };
  db.vaultContacts[contact.id] = contact;
  saveDb();
  return sendJson(res, 201, { ok: true, contact: vaultContactView(contact) });
}
async function handleVaultImportContacts(req, res) {
  const me = requireAuth(req, res); if (!me) return;
  const body = await readJsonBody(req, 2 * 1024 * 1024);
  const incoming = Array.isArray(body.contacts) ? body.contacts : [];
  if (!incoming.length) return fail(res, 400, 'ما وصلت أرقام للاستيراد');
  if (incoming.length > 2000) return fail(res, 413, 'أرسل الأرقام على دفعات أصغر');
  const mine = myVaultContacts(me);
  const seen = new Set(mine.map(c => vaultContactKey(c.name, c.phone)));
  let added = 0, skipped = 0;
  for (const item of incoming) {
    if (!item || typeof item !== 'object') { skipped++; continue; }
    const name = cleanText(item.name, 120);
    const phone = cleanVaultPhone(item.phone);
    if (!name || !validVaultPhone(phone)) { skipped++; continue; }
    const key = vaultContactKey(name, phone);
    if (seen.has(key)) { skipped++; continue; }
    if (mine.length + added >= MAX_VAULT_CONTACTS) { skipped++; continue; }
    const contact = { id: newId('vc'), ownerId: me.id, name, phone,
      createdAt: nowIso(), updatedAt: nowIso() };
    db.vaultContacts[contact.id] = contact;
    seen.add(key); added++;
  }
  if (added) saveDb();
  return sendJson(res, 200, { ok: true, added, skipped,
    total: myVaultContacts(me).length });
}
async function handleVaultUpdateContact(req, res, contactId) {
  const me = requireAuth(req, res); if (!me) return;
  const contact = db.vaultContacts[contactId];
  if (!contact || contact.ownerId !== me.id)
    return fail(res, 404, 'الرقم غير موجود في مستودعك');
  const body = await readJsonBody(req);
  const name = cleanText(body.name, 120);
  const phone = cleanVaultPhone(body.phone);
  if (!name) return fail(res, 400, 'اكتب اسم صاحب الرقم');
  if (!validVaultPhone(phone)) return fail(res, 400, 'اكتب رقم جوال صحيح');
  contact.name = name; contact.phone = phone; contact.updatedAt = nowIso();
  saveDb();
  return sendJson(res, 200, { ok: true, contact: vaultContactView(contact) });
}
function handleVaultDeleteContact(req, res, contactId) {
  const me = requireAuth(req, res); if (!me) return;
  const contact = db.vaultContacts[contactId];
  if (!contact || contact.ownerId !== me.id)
    return fail(res, 404, 'الرقم غير موجود في مستودعك');
  delete db.vaultContacts[contactId];
  saveDb();
  return sendJson(res, 200, { ok: true, deletedId: contactId });
}
function handleVaultExport(req, res) {
  const me = requireAuth(req, res); if (!me) return;
  // تصدير قابل للاستعادة: الأرقام كاملة، والوسائط ببياناتها (الملفات تنزّل واحداً واحداً)
  return sendJson(res, 200, { ok: true, app: 'No Name', kind: 'vault-export',
    exportedAt: nowIso(),
    contacts: myVaultContacts(me).map(c => ({ name: c.name, phone: c.phone })),
    media: myVaultMedia(me).map(m => ({ type: m.type, title: m.title,
      fileName: m.originalName || m.title, size: m.size, createdAt: m.createdAt })) });
}
function handleVaultUploadMedia(req, res, url) {
  const me = requireAuth(req, res);
  if (!me) { req.resume(); return; }
  const contentType = String(req.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
  const isPhoto = contentType.startsWith('image/');
  const isVideo = contentType.startsWith('video/');
  if (!isPhoto && !isVideo) {
    req.resume();
    return fail(res, 415, 'المستودع يقبل صورة أو فيديو بس');
  }
  const maxBytes = isPhoto ? 8 * 1024 * 1024 : MAX_VIDEO_BYTES;
  const usage = vaultUsage(me);
  if (usage.mediaItems >= MAX_VAULT_MEDIA_ITEMS) {
    req.resume();
    return fail(res, 413, 'مستودع الصور والفيديوهات مليان (الحد ' + MAX_VAULT_MEDIA_ITEMS + ' ملف)');
  }
  const declared = parseInt(req.headers['content-length'] || '0', 10);
  if (declared > maxBytes) {
    req.resume();
    return fail(res, 413, isPhoto ? 'الصورة أكبر من 8MB' : 'الفيديو أكبر من 20MB');
  }
  if (declared > 0 && usage.mediaBytes + declared > MAX_VAULT_MEDIA_BYTES) {
    req.resume();
    return fail(res, 413, 'سعة المستودع خلصت، احذف شيئاً قديماً أولاً');
  }
  const fileNameHeader = decodeHeaderValue(req.headers['x-file-name'] || url.searchParams.get('fileName') || '');
  let ext = path.extname(path.basename(fileNameHeader)).toLowerCase();
  const IMAGE_EXTS = { '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg', '.png': 'image/png', '.webp': 'image/webp', '.gif': 'image/gif' };
  const allowedExts = isPhoto ? IMAGE_EXTS : VIDEO_EXTS;
  if (ext && !allowedExts[ext]) { req.resume(); return fail(res, 415, isPhoto ? 'صيغة الصورة غير مدعومة' : 'صيغة الفيديو غير مدعومة'); }
  if (!ext) ext = Object.keys(allowedExts).find(e => allowedExts[e] === contentType) || (isPhoto ? '.jpg' : '.mp4');
  const title = cleanText(
    decodeHeaderValue(req.headers['x-vault-title'] || '') ||
    path.basename(fileNameHeader, ext) || (isPhoto ? 'صورة' : 'فيديو'), 200);
  const mediaId = newId('vm');
  const storedName = 'vault-' + mediaId + ext;
  const filePath = path.join(UPLOADS_DIR, storedName);
  const out = fs.createWriteStream(filePath);
  let size = 0;
  let rejected = false;
  req.on('data', chunk => {
    if (rejected) return;
    size += chunk.length;
    if (size > maxBytes || usage.mediaBytes + size > MAX_VAULT_MEDIA_BYTES) {
      rejected = true;
      out.destroy();
      fs.unlink(filePath, () => {});
      fail(res, 413, size > maxBytes
        ? (isPhoto ? 'الصورة أكبر من 8MB' : 'الفيديو أكبر من 20MB')
        : 'سعة المستودع خلصت، احذف شيئاً قديماً أولاً');
      req.resume();
      return;
    }
    if (!out.write(chunk)) { req.pause(); out.once('drain', () => req.resume()); }
  });
  req.on('end', () => {
    if (rejected) return;
    out.end(() => {
      if (size === 0) {
        fs.unlink(filePath, () => {});
        return fail(res, 400, 'الملف فاضي');
      }
      const media = { id: mediaId, ownerId: me.id, type: isPhoto ? 'photo' : 'video',
        title, originalName: path.basename(fileNameHeader) || (title + ext),
        fileName: storedName, contentType: allowedExts[ext] || contentType,
        size, createdAt: nowIso() };
      db.vaultMedia[media.id] = media;
      try { saveDb(); } catch (e) {
        delete db.vaultMedia[media.id];
        fs.unlink(filePath, () => {});
        return fail(res, 500, 'ما قدرنا نحفظ الملف في المستودع، حاول مرة ثانية');
      }
      return sendJson(res, 201, { ok: true, media: vaultMediaView(media), usage: vaultUsage(me) });
    });
  });
  req.on('error', () => {
    out.destroy();
    fs.unlink(filePath, () => {});
    if (!res.headersSent) fail(res, 400, 'انقطع الرفع، حاول مرة ثانية');
  });
  out.on('error', () => {
    if (!res.headersSent) fail(res, 500, 'ما قدرنا نحفظ الملف في المستودع، حاول مرة ثانية');
  });
}
function handleVaultMediaFile(req, res, mediaId) {
  const me = requireAuth(req, res); if (!me) return;
  const media = db.vaultMedia[mediaId];
  if (!media || media.ownerId !== me.id)
    return fail(res, 404, 'الملف غير موجود في مستودعك');
  const filePath = path.join(UPLOADS_DIR, path.basename(media.fileName || ''));
  let stat;
  try { stat = fs.statSync(filePath); } catch (_) { return fail(res, 404, 'ملف المستودع غير موجود'); }
  const total = stat.size;
  const headers = { 'Content-Type': media.contentType || 'application/octet-stream',
    'Accept-Ranges': 'bytes', 'Content-Disposition': 'inline',
    'Cache-Control': 'private, no-store', ...CORS_HEADERS };
  const range = req.headers.range;
  const match = range && /^bytes=(\d*)-(\d*)$/.exec(String(range).trim());
  if (match && (match[1] !== '' || match[2] !== '')) {
    let start, end;
    if (match[1] === '') {
      const suffix = parseInt(match[2], 10);
      start = Math.max(total - suffix, 0); end = total - 1;
    } else {
      start = parseInt(match[1], 10);
      end = match[2] === '' ? total - 1 : Math.min(parseInt(match[2], 10), total - 1);
    }
    if (start > end || start >= total) {
      res.writeHead(416, { 'Content-Range': 'bytes */' + total, ...CORS_HEADERS });
      return res.end();
    }
    res.writeHead(206, { ...headers,
      'Content-Range': 'bytes ' + start + '-' + end + '/' + total,
      'Content-Length': end - start + 1 });
    if (req.method === 'HEAD') return res.end();
    return fs.createReadStream(filePath, { start, end }).pipe(res);
  }
  res.writeHead(200, { ...headers, 'Content-Length': total });
  if (req.method === 'HEAD') return res.end();
  return fs.createReadStream(filePath).pipe(res);
}
function handleVaultDeleteMedia(req, res, mediaId) {
  const me = requireAuth(req, res); if (!me) return;
  const media = db.vaultMedia[mediaId];
  if (!media || media.ownerId !== me.id)
    return fail(res, 404, 'الملف غير موجود في مستودعك');
  delete db.vaultMedia[mediaId];
  saveDb();
  fs.unlink(path.join(UPLOADS_DIR, path.basename(media.fileName || '')), () => {});
  return sendJson(res, 200, { ok: true, deletedId: mediaId });
}

// ---------- حالات 24 ساعة (قصص) ----------
const STORY_TTL_MS = 24 * 60 * 60 * 1000;
const MAX_STORY_PHOTO_BYTES = 8 * 1024 * 1024;
const STORY_PHOTO_EXTS = { '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg', '.png': 'image/png', '.webp': 'image/webp', '.gif': 'image/gif' };
function pruneStories() {
  let changed = false;
  const now = Date.now();
  for (const st of Object.values(db.stories)) {
    if (now - Date.parse(st.createdAt || 0) > STORY_TTL_MS) {
      if (st.fileName) fs.unlink(path.join(UPLOADS_DIR, path.basename(st.fileName)), () => {});
      delete db.stories[st.id];
      changed = true;
    }
  }
  if (changed) { try { saveDb(); } catch (_) {} }
}
function storyView(st, viewer) {
  const owner = accountById(st.ownerId);
  return {
    id: st.id, ownerId: st.ownerId, owner: miniUser(owner),
    ownerName: owner ? owner.displayName : '',
    type: st.type, text: st.text || '',
    fileUrl: st.fileName ? '/api/stories/' + st.id + '/file' : '',
    contentType: st.contentType || '', size: st.size || 0,
    isMine: !!(viewer && viewer.id === st.ownerId),
    createdAt: st.createdAt,
    expiresAt: new Date(Date.parse(st.createdAt) + STORY_TTL_MS).toISOString()
  };
}
function canSeeStory(st, viewer) {
  if (!viewer) return false;
  if (viewer.id === st.ownerId) return true;
  const owner = accountById(st.ownerId);
  if (!owner) return false;
  if (blockedEither(owner, viewer)) return false;
  if (owner.visibleInSearch === false && !(viewer.friends || []).includes(owner.id)) return false;
  return true;
}
async function handleCreateStory(req, res, url) {
  const me = requireAuth(req, res);
  if (!me) { req.resume(); return; }
  pruneStories();
  const type = cleanText(url.searchParams.get('type') || req.headers['x-story-type'] || 'text', 20).toLowerCase();
  if (type === 'text') {
    const body = await readJsonBody(req);
    const text = cleanText(body.text, 500);
    if (!text) return fail(res, 400, 'اكتب حالتك أولاً');
    const st = { id: newId('s'), ownerId: me.id, type: 'text', text, fileName: '', contentType: '', size: 0, createdAt: nowIso() };
    db.stories[st.id] = st;
    saveDb();
    return sendJson(res, 201, { ok: true, story: storyView(st, me) });
  }
  if (!['photo', 'video'].includes(type)) { req.resume(); return fail(res, 400, 'نوع الحالة لازم يكون text أو photo أو video'); }
  const maxBytes = type === 'photo' ? MAX_STORY_PHOTO_BYTES : MAX_VIDEO_BYTES;
  const declared = parseInt(req.headers['content-length'] || '0', 10);
  if (declared > maxBytes) { req.resume(); return fail(res, 413, type === 'photo' ? 'الصورة أكبر من 8MB' : 'الفيديو أكبر من 20MB'); }
  const fileNameHeader = decodeHeaderValue(req.headers['x-file-name'] || url.searchParams.get('fileName') || '');
  const contentType = String(req.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
  let ext = path.extname(path.basename(fileNameHeader)).toLowerCase();
  const allowed = type === 'photo' ? STORY_PHOTO_EXTS : VIDEO_EXTS;
  if (ext && !allowed[ext]) { req.resume(); return fail(res, 415, 'صيغة الملف غير مدعومة للحالة'); }
  if (!ext) ext = Object.keys(allowed).find(e => allowed[e] === contentType) || (type === 'photo' ? '.jpg' : '.mp4');
  const caption = cleanText(decodeHeaderValue(req.headers['x-story-text'] || '') || url.searchParams.get('text') || '', 500);
  const storyId = newId('s');
  const storedName = storyId + ext;
  fs.mkdirSync(UPLOADS_DIR, { recursive: true });
  const filePath = path.join(UPLOADS_DIR, storedName);
  const out = fs.createWriteStream(filePath);
  let size = 0, rejected = false;
  req.on('data', chunk => {
    if (rejected) return;
    size += chunk.length;
    if (size > maxBytes) {
      rejected = true; out.destroy(); fs.unlink(filePath, () => {});
      fail(res, 413, 'الملف كبير زيادة'); req.resume(); return;
    }
    if (!out.write(chunk)) { req.pause(); out.once('drain', () => req.resume()); }
  });
  req.on('end', () => {
    if (rejected) return;
    out.end(() => {
      if (size === 0) { fs.unlink(filePath, () => {}); return fail(res, 400, 'الملف فاضي'); }
      const st = { id: storyId, ownerId: me.id, type, text: caption, fileName: storedName,
        contentType: allowed[ext] || contentType, size, createdAt: nowIso() };
      db.stories[st.id] = st;
      try { saveDb(); } catch (e) {
        delete db.stories[st.id]; fs.unlink(filePath, () => {});
        return fail(res, 500, 'ما قدرنا نحفظ الحالة، حاول مرة ثانية');
      }
      return sendJson(res, 201, { ok: true, story: storyView(st, me) });
    });
  });
  req.on('error', () => { out.destroy(); fs.unlink(filePath, () => {}); if (!res.headersSent) fail(res, 400, 'انقطع الرفع، حاول مرة ثانية'); });
  out.on('error', () => { if (!res.headersSent) fail(res, 500, 'ما قدرنا نحفظ الحالة، حاول مرة ثانية'); });
}
function handleListStories(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  pruneStories();
  const stories = Object.values(db.stories)
    .filter(st => canSeeStory(st, me))
    .sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)))
    .map(st => storyView(st, me));
  return sendJson(res, 200, { ok: true, stories });
}
function accountFromTokenParam(url) {
  const token = cleanText(url.searchParams.get('token'), 200);
  if (!token) return null;
  const session = db.sessions[sha256(token)];
  if (!session || Date.now() > session.expiresAt) return null;
  return accountById(session.userId) || null;
}
function handleStoryFile(req, res, storyId, url) {
  const viewer = accountFromRequest(req) || accountFromTokenParam(url);
  const st = db.stories[storyId];
  if (!st) return fail(res, 404, 'الحالة غير موجودة أو انتهت');
  if (!canSeeStory(st, viewer)) return fail(res, viewer ? 403 : 401, 'ما تقدر تشوف هذه الحالة');
  const filePath = path.join(UPLOADS_DIR, path.basename(st.fileName || ''));
  let stat;
  try { stat = fs.statSync(filePath); } catch (_) { return fail(res, 404, 'ملف الحالة غير موجود'); }
  const total = stat.size;
  const headers = { 'Content-Type': st.contentType || 'application/octet-stream', 'Accept-Ranges': 'bytes', 'Content-Disposition': 'inline', ...CORS_HEADERS };
  const range = req.headers.range;
  const match = range && /^bytes=(\d*)-(\d*)$/.exec(String(range).trim());
  if (match && (match[1] !== '' || match[2] !== '')) {
    let start, end;
    if (match[1] === '') { const suffix = parseInt(match[2], 10); start = Math.max(total - suffix, 0); end = total - 1; }
    else { start = parseInt(match[1], 10); end = match[2] === '' ? total - 1 : Math.min(parseInt(match[2], 10), total - 1); }
    if (start > end || start >= total) { res.writeHead(416, { 'Content-Range': 'bytes */' + total, ...CORS_HEADERS }); return res.end(); }
    res.writeHead(206, { ...headers, 'Content-Range': 'bytes ' + start + '-' + end + '/' + total, 'Content-Length': end - start + 1 });
    if (req.method === 'HEAD') return res.end();
    return fs.createReadStream(filePath, { start, end }).pipe(res);
  }
  res.writeHead(200, { ...headers, 'Content-Length': total });
  if (req.method === 'HEAD') return res.end();
  return fs.createReadStream(filePath).pipe(res);
}
function handleDeleteStory(req, res, storyId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const st = db.stories[storyId];
  if (!st) return fail(res, 404, 'الحالة غير موجودة');
  if (st.ownerId !== me.id) return fail(res, 403, 'صاحب الحالة بس يقدر يحذفها');
  delete db.stories[storyId];
  saveDb();
  if (st.fileName) fs.unlink(path.join(UPLOADS_DIR, path.basename(st.fileName)), () => {});
  return sendJson(res, 200, { ok: true, deletedId: storyId });
}

// ---------- الرسائل الخاصة ----------
function replySnapshot(me, other, replyToId) {
  const id = String(replyToId || '').trim();
  if (!id) return null;
  const target = db.messages.find(m => m.id === id);
  const sameConversation = target && ((target.fromUserId === me.id && target.toUserId === other.id) ||
    (target.fromUserId === other.id && target.toUserId === me.id));
  if (!sameConversation || target.deleted) return { error: 'الرسالة اللي ترد عليها غير موجودة' };
  const sender = accountById(target.fromUserId);
  const type = target.type || 'text';
  return {
    id: target.id, fromUserId: target.fromUserId,
    senderName: sender ? sender.displayName : 'لاعب', type,
    text: type === 'voice' ? '🎙️ رسالة صوتية' : cleanText(target.text, 240)
  };
}
async function handleSendMessage(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const toUserId = String(body.toUserId || body.to || body.recipientId || '').trim();
  const text = cleanText(body.text, 2000);
  if (!toUserId) return fail(res, 400, 'اكتب أيدي الشخص اللي ترسل له');
  if (!text) return fail(res, 400, 'اكتب نص الرسالة');
  const other = accountById(toUserId);
  if (!other) return fail(res, 404, 'الشخص غير موجود');
  if (other.id === me.id) return fail(res, 400, 'ما تقدر ترسل لنفسك');
  if (blockedEither(me, other)) return fail(res, 403, 'ما تقدر ترسل لهذا الشخص');
  const replyTo = replySnapshot(me, other, body.replyToId);
  if (replyTo && replyTo.error) return fail(res, 400, replyTo.error);
  const message = {
    id: newId('m'), fromUserId: me.id, toUserId: other.id,
    text, replyTo, createdAt: nowIso(), readAt: null
  };
  db.messages.push(message);
  typingAt.delete(me.id + '>' + other.id);
  saveDb();
  return sendJson(res, 201, { ok: true, message: messageView(message, me.id) });
}
function handleGetConversation(req, res, userId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const other = accountById(userId);
  if (!other) return fail(res, 404, 'الشخص غير موجود');
  let changed = false;
  const all = db.messages
    .filter(m => (m.fromUserId === me.id && m.toUserId === other.id) ||
                 (m.fromUserId === other.id && m.toUserId === me.id))
    .sort((a, b) => String(a.createdAt).localeCompare(String(b.createdAt)) || a.id.localeCompare(b.id));
  for (const m of all) {
    if (m.toUserId === me.id && !m.readAt) { m.readAt = nowIso(); changed = true; }
  }
  if (changed) saveDb();
  const messages = all.slice(-200).map(m => messageView(m, me.id));
  const typing = Date.now() - (typingAt.get(other.id + '>' + me.id) || 0) < 6000;
  return sendJson(res, 200, { ok: true, user: publicUser(other, me), messages, typing });
}
async function handleTyping(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const other = accountById(String(body.toUserId || '').trim());
  if (!other || other.id === me.id || blockedEither(me, other)) return fail(res, 404, 'الشخص غير موجود');
  typingAt.set(me.id + '>' + other.id, Date.now());
  return sendJson(res, 200, { ok: true });
}

// تفاعل على رسالة خاصة: يوصل الطرفين، والضغط على نفس التفاعل يلغيه
const REACTION_EMOJIS = ['❤️', '😂', '🔥', '👍'];
async function handleReactMessage(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const m = db.messages.find(x => x.id === String(body.messageId || ''));
  if (!m) return fail(res, 404, 'الرسالة غير موجودة');
  if (m.fromUserId !== me.id && m.toUserId !== me.id)
    return fail(res, 403, 'هذه الرسالة مو لك');
  if (m.deleted) return fail(res, 400, 'الرسالة محذوفة');
  const emoji = String(body.emoji || '');
  if (emoji && !REACTION_EMOJIS.includes(emoji))
    return fail(res, 400, 'تفاعل غير مدعوم');
  m.reactions = m.reactions || {};
  if (!emoji || m.reactions[me.id] === emoji) delete m.reactions[me.id];
  else m.reactions[me.id] = emoji;
  saveDb();
  return sendJson(res, 200, { ok: true, message: messageView(m, me.id) });
}

// تعديل رسالتي عند الكل (المرسل بس، نصية وغير محذوفة)
async function handleEditMessage(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const m = db.messages.find(x => x.id === String(body.messageId || ''));
  if (!m) return fail(res, 404, 'الرسالة غير موجودة');
  if (m.fromUserId !== me.id) return fail(res, 403, 'تقدر تعدّل رسائلك بس');
  if (m.deleted) return fail(res, 400, 'الرسالة محذوفة');
  if ((m.type || 'text') !== 'text') return fail(res, 400, 'هذه الرسالة ما تتعدل');
  const text = cleanText(body.text, 2000);
  if (!text) return fail(res, 400, 'اكتب نص الرسالة');
  m.text = text;
  m.editedAt = nowIso();
  saveDb();
  return sendJson(res, 200, { ok: true, message: messageView(m, me.id) });
}
// حذف رسالتي عند الكل (المرسل بس)
async function handleDeleteMessage(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const m = db.messages.find(x => x.id === String(body.messageId || ''));
  if (!m) return fail(res, 404, 'الرسالة غير موجودة');
  if (m.fromUserId !== me.id) return fail(res, 403, 'تقدر تحذف رسائلك بس');
  m.deleted = true;
  m.text = '';
  m.editedAt = null;
  m.replyTo = null;
  m.reactions = {};
  saveDb();
  return sendJson(res, 200, { ok: true, message: messageView(m, me.id) });
}
function handleListConversations(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const byOther = new Map();
  for (const m of db.messages) {
    if (m.fromUserId !== me.id && m.toUserId !== me.id) continue;
    const otherId = m.fromUserId === me.id ? m.toUserId : m.fromUserId;
    const entry = byOther.get(otherId) || { user: publicUser(accountById(otherId), me), lastMessage: null, unreadCount: 0 };
    if (!entry.lastMessage || String(m.createdAt) >= String(entry.lastMessage.createdAt)) {
      entry.lastMessage = messageView(m, me.id);
    }
    if (m.toUserId === me.id && !m.readAt) entry.unreadCount++;
    byOther.set(otherId, entry);
  }
  const conversations = [...byOther.values()]
    .filter(c => c.user)
    .sort((a, b) => String(b.lastMessage.createdAt).localeCompare(String(a.lastMessage.createdAt)));
  return sendJson(res, 200, { ok: true, conversations });
}


// رسالة صوتية خاصة: الرفع raw body، والتنزيل للمرسل والمستلم فقط
const MAX_VOICE_BYTES = 5 * 1024 * 1024;
function handleUploadVoiceMessage(req, res, url) {
  const me = requireAuth(req, res);
  if (!me) { req.resume(); return; }
  const toUserId = String(url.searchParams.get('toUserId') || '').trim();
  const durationMs = Math.max(0, Math.min(600000,
    parseInt(url.searchParams.get('durationMs') || '0', 10) || 0));
  const other = accountById(toUserId);
  if (!other) { req.resume(); return fail(res, 404, 'الشخص غير موجود'); }
  if (other.id === me.id) { req.resume(); return fail(res, 400, 'ما تقدر ترسل لنفسك'); }
  if (blockedEither(me, other)) { req.resume(); return fail(res, 403, 'ما تقدر ترسل لهذا الشخص'); }
  const declared = parseInt(req.headers['content-length'] || '0', 10);
  if (declared > MAX_VOICE_BYTES) { req.resume(); return fail(res, 413, 'الرسالة الصوتية أكبر من 5MB'); }
  const id = newId('m');
  const storedName = 'voice-' + id + '.m4a';
  const filePath = path.join(UPLOADS_DIR, storedName);
  const out = fs.createWriteStream(filePath);
  let size = 0, rejected = false;
  req.on('data', chunk => {
    if (rejected) return;
    size += chunk.length;
    if (size > MAX_VOICE_BYTES) {
      rejected = true; out.destroy(); fs.unlink(filePath, () => {});
      fail(res, 413, 'الرسالة الصوتية أكبر من 5MB'); req.resume(); return;
    }
    if (!out.write(chunk)) { req.pause(); out.once('drain', () => req.resume()); }
  });
  req.on('end', () => {
    if (rejected) return;
    out.end(() => {
      if (size === 0) { fs.unlink(filePath, () => {}); return fail(res, 400, 'ملف الصوت فاضي'); }
      const message = {
        id, fromUserId: me.id, toUserId: other.id,
        text: '🎙️ رسالة صوتية', type: 'voice', durationMs,
        fileName: storedName, contentType: 'audio/mp4',
        createdAt: nowIso(), readAt: null
      };
      db.messages.push(message);
      try { saveDb(); } catch (e) {
        db.messages = db.messages.filter(m => m.id !== id);
        fs.unlink(filePath, () => {});
        return fail(res, 500, 'ما قدرنا نحفظ الرسالة الصوتية، حاول مرة ثانية');
      }
      return sendJson(res, 201, { ok: true, message: messageView(message, me.id) });
    });
  });
  req.on('error', () => {
    out.destroy(); fs.unlink(filePath, () => {});
    if (!res.headersSent) fail(res, 400, 'انقطع الرفع، حاول مرة ثانية');
  });
  out.on('error', () => {
    if (!res.headersSent) fail(res, 500, 'ما قدرنا نحفظ الرسالة الصوتية');
  });
}
function handleVoiceMessageFile(req, res, messageId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const m = db.messages.find(x => x.id === messageId && x.type === 'voice');
  if (!m) return fail(res, 404, 'الرسالة الصوتية غير موجودة');
  if (m.fromUserId !== me.id && m.toUserId !== me.id)
    return fail(res, 403, 'هذه الرسالة الصوتية خاصة بطرفي المحادثة');
  const filePath = path.join(UPLOADS_DIR, path.basename(m.fileName || ''));
  let stat;
  try { stat = fs.statSync(filePath); } catch (_) { return fail(res, 404, 'ملف الصوت غير موجود'); }
  res.writeHead(200, {
    'Content-Type': m.contentType || 'audio/mp4',
    'Content-Length': stat.size, 'Accept-Ranges': 'bytes',
    'Content-Disposition': 'inline', ...CORS_HEADERS
  });
  return fs.createReadStream(filePath).pipe(res);
}

// ---------- إشارات الاتصال الخاص (رنين/قبول/رفض/إنهاء) ----------
// الرنين/القبول هنا، والصوت المباشر WebRTC وإشاراته تحت (SDP/ICE عبر الخادم).
const CALL_RING_TTL_MS = 60 * 1000;
function pruneCalls() {
  const now = Date.now();
  let changed = false;
  for (const call of db.calls) {
    if (call.status === 'ringing' && now - Date.parse(call.createdAt) > CALL_RING_TTL_MS) {
      call.status = 'missed'; call.endedAt = nowIso(); changed = true;
    }
  }
  const before = db.calls.length;
  db.calls = db.calls.filter(c => now - Date.parse(c.createdAt) < 24 * 60 * 60 * 1000);
  if (db.calls.length !== before) changed = true;
  if (changed) saveDb();
}
function callView(call, viewer) {
  return {
    id: call.id, status: call.status,
    callerId: call.callerId, calleeId: call.calleeId,
    caller: publicUser(accountById(call.callerId), viewer),
    callee: publicUser(accountById(call.calleeId), viewer),
    direction: viewer && viewer.id === call.callerId ? 'outgoing' : 'incoming',
    createdAt: call.createdAt, answeredAt: call.answeredAt || null,
    endedAt: call.endedAt || null
  };
}
function activeCallFor(userId) {
  pruneCalls();
  return db.calls.find(c => ['ringing','accepted'].includes(c.status) &&
    (c.callerId === userId || c.calleeId === userId)) || null;
}
async function handleStartCall(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const body = await readJsonBody(req);
  const target = resolveTargetUser(body, null, me);
  if (target.error) return fail(res, target.status || 400, target.error, { candidates: target.candidates });
  if (!target.account) return fail(res, 404, 'الشخص غير موجود');
  if (target.account.id === me.id) return fail(res, 400, 'ما تقدر تتصل على نفسك');
  if (blockedEither(me, target.account)) return fail(res, 403, 'ما تقدر تتصل على هذا الشخص');
  const mine = activeCallFor(me.id);
  if (mine && mine.calleeId === target.account.id && mine.status === 'ringing') {
    return sendJson(res, 200, { ok: true, call: callView(mine, me) });
  }
  if (mine) return fail(res, 409, 'عندك اتصال شغال الحين');
  if (activeCallFor(target.account.id)) return fail(res, 409, 'الشخص مشغول باتصال ثانٍ');
  const call = {
    id: newId('c'), callerId: me.id, calleeId: target.account.id,
    status: 'ringing', createdAt: nowIso(), answeredAt: null, endedAt: null
  };
  db.calls.push(call);
  saveDb();
  return sendJson(res, 201, { ok: true, call: callView(call, me) });
}
function handleIncomingCalls(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  pruneCalls();
  const calls = db.calls
    .filter(c => c.calleeId === me.id && c.status === 'ringing')
    .sort((a,b) => String(b.createdAt).localeCompare(String(a.createdAt)))
    .map(c => callView(c, me));
  return sendJson(res, 200, { ok: true, calls, call: calls[0] || null });
}
function findParticipantCall(me, callId) {
  pruneCalls();
  const call = db.calls.find(c => c.id === callId) || null;
  if (!call || (call.callerId !== me.id && call.calleeId !== me.id)) return null;
  return call;
}
function handleGetCall(req, res, callId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const call = findParticipantCall(me, callId);
  if (!call) return fail(res, 404, 'الاتصال غير موجود');
  return sendJson(res, 200, { ok: true, call: callView(call, me) });
}
async function handleCallAction(req, res, callId, action) {
  const me = requireAuth(req, res);
  if (!me) return;
  await readJsonBody(req).catch(() => ({}));
  const call = findParticipantCall(me, callId);
  if (!call) return fail(res, 404, 'الاتصال غير موجود');
  if (action === 'accept') {
    if (call.calleeId !== me.id) return fail(res, 403, 'المتصل به بس يقدر يقبل');
    if (call.status !== 'ringing') return fail(res, 409, 'الاتصال ما عاد يرن');
    call.status = 'accepted'; call.answeredAt = nowIso();
  } else if (action === 'reject') {
    if (call.calleeId !== me.id) return fail(res, 403, 'المتصل به بس يقدر يرفض');
    if (call.status === 'ringing') { call.status = 'rejected'; call.endedAt = nowIso(); }
  } else if (action === 'end') {
    if (['ringing','accepted'].includes(call.status)) {
      call.status = 'ended'; call.endedAt = nowIso();
    }
  }
  saveDb();
  return sendJson(res, 200, { ok: true, call: callView(call, me) });
}



// ---------- قوائم البروفايل: أصدقاء/متابِعون/غرف/منشورات ----------
function socialView(account, viewer) {
  ensureRequestFields(account);
  const friends = (account.friends || []).map(id => accountById(id)).filter(Boolean)
    .map(a => publicUser(a, viewer));
  const followers = [...new Set([...(account.friendRequestsIn || []), ...(account.friends || [])])]
    .map(id => accountById(id)).filter(Boolean).map(a => publicUser(a, viewer));
  const following = [...new Set([...(account.friendRequestsOut || []), ...(account.friends || [])])]
    .map(id => accountById(id)).filter(Boolean).map(a => publicUser(a, viewer));
  const rooms = Object.values(db.rooms)
    .filter(r => r.ownerId === account.id || (r.members || []).includes(account.id))
    .map(r => roomView(r, viewer));
  const posts = Object.values(db.videos)
    .filter(v => v.ownerId === account.id && canSeeVideo(v, viewer))
    .sort((a,b) => String(b.createdAt).localeCompare(String(a.createdAt)))
    .map(v => videoView(v, viewer));
  return { friends, followers, following, rooms, posts,
    counts: { friends: friends.length, followers: followers.length,
      following: following.length, rooms: rooms.length, posts: posts.length } };
}
function handleUserSocial(req, res, userId) {
  const viewer = requireAuth(req, res);
  if (!viewer) return;
  const account = accountById(userId);
  if (!account) return fail(res, 404, 'الشخص غير موجود');
  const isFriend = (viewer.friends || []).includes(account.id);
  if (account.visibleInSearch === false && viewer.id !== account.id && !isFriend) {
    return fail(res, 404, 'الشخص غير موجود');
  }
  return sendJson(res, 200, { ok: true, user: publicUser(account, viewer),
    ...socialView(account, viewer) });
}

// ---------- إشارات WebRTC (SDP/ICE) للاتصال الخاص والغرف ----------
// الصوت نفسه يروح مباشرة بين الجوالين (P2P)؛ الخادم يمرر الإشارات بس.
let signalSeq = db.signals.reduce((m, x) => Math.max(m, x.seq || 0), 0);
function pruneSignals() {
  const cutoff = Date.now() - 10 * 60 * 1000;
  db.signals = db.signals.filter(x => Date.parse(x.createdAt) > cutoff).slice(-2000);
}
function pushSignal(scope, scopeId, fromUserId, toUserId, body) {
  const type = String(body.type || '').trim();
  if (!['offer','answer','ice','bye','restart','renegotiate','share-on','share-off','gift'].includes(type)) return { error: 'نوع إشارة غير صحيح' };
  const data = body.data === undefined ? '' : String(body.data);
  if (data.length > 60000) return { error: 'الإشارة كبيرة زيادة' };
  pruneSignals();
  const sig = { seq: ++signalSeq, id: newId('s'), scope, scopeId,
    fromUserId, toUserId: toUserId || null, type, data, createdAt: nowIso() };
  db.signals.push(sig);
  saveDb();
  return { signal: { seq: sig.seq, fromUserId, type, createdAt: sig.createdAt } };
}
function listSignals(scope, scopeId, meId, after) {
  pruneSignals();
  return db.signals
    .filter(x => x.scope === scope && x.scopeId === scopeId && x.seq > after
      && x.fromUserId !== meId && (!x.toUserId || x.toUserId === meId))
    .map(x => ({ seq: x.seq, fromUserId: x.fromUserId, type: x.type,
      data: x.data, createdAt: x.createdAt }));
}
async function handleCallSignal(req, res, callId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const call = findParticipantCall(me, callId);
  if (!call) return fail(res, 404, 'الاتصال غير موجود');
  if (!['ringing','accepted'].includes(call.status)) return fail(res, 409, 'الاتصال انتهى');
  const body = await readJsonBody(req);
  const otherId = call.callerId === me.id ? call.calleeId : call.callerId;
  const out = pushSignal('call', callId, me.id, otherId, body);
  if (out.error) return fail(res, 400, out.error);
  return sendJson(res, 201, { ok: true, signal: out.signal });
}
function handleCallSignals(req, res, callId, url) {
  const me = requireAuth(req, res);
  if (!me) return;
  const call = findParticipantCall(me, callId);
  if (!call) return fail(res, 404, 'الاتصال غير موجود');
  const after = parseInt(url.searchParams.get('after') || '0', 10) || 0;
  const signals = listSignals('call', callId, me.id, after);
  return sendJson(res, 200, { ok: true, signals,
    lastSeq: signals.length ? signals[signals.length-1].seq : after,
    call: callView(call, me) });
}
async function handleRoomSignal(req, res, roomId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const room = db.rooms[roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  if (!(room.members || []).includes(me.id)) return fail(res, 403, 'لازم تدخل الغرفة أولاً');
  const body = await readJsonBody(req);
  const toUserId = String(body.toUserId || '').trim();
  const isGift = String(body.type || '') === 'gift';
  if (isGift) {
    let gift = {};
    try { gift = JSON.parse(String(body.data || '{}')); } catch (_) {}
    if (!['crown','fire','rocket','trophy','confetti'].includes(gift.gift))
      return fail(res, 400, 'هدية غير مدعومة');
    body.data = JSON.stringify({ gift: gift.gift, fromName: me.displayName });
  } else if (!toUserId || !(room.members || []).includes(toUserId)) {
    return fail(res, 400, 'الشخص مو موجود في الغرفة');
  }
  // إشارة الغرفة = أنا منضم بالصوت؛ حدّث حضوري حتى لا أختفي من mesh
  touchVoiceMember(room, me.id, !!body.muted);
  const out = pushSignal('room', roomId, me.id, isGift ? null : toUserId, body);
  if (out.error) return fail(res, 400, out.error);
  return sendJson(res, 201, { ok: true, signal: out.signal });
}
function handleRoomSignals(req, res, roomId, url) {
  const me = requireAuth(req, res);
  if (!me) return;
  const room = db.rooms[roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  if (!(room.members || []).includes(me.id)) return fail(res, 403, 'لازم تدخل الغرفة أولاً');
  const after = parseInt(url.searchParams.get('after') || '0', 10) || 0;
  if (url.searchParams.get('voice') === '1') {
    touchVoiceMember(room, me.id, url.searchParams.get('muted') === '1');
  } else pruneVoiceMembers(room);
  const signals = listSignals('room', roomId, me.id, after);
  return sendJson(res, 200, { ok: true, signals,
    lastSeq: signals.length ? signals[signals.length-1].seq : after,
    room: roomView(room, me) });
}

// ---------- دعوات الغرف + الإشعارات المجمعة ----------
function inviteView(inv, viewer) {
  const room = db.rooms[inv.roomId];
  return {
    id: inv.id, status: inv.status, roomId: inv.roomId,
    roomName: room ? room.name : inv.roomName,
    room: room ? roomView(room, viewer) : null,
    fromUserId: inv.fromUserId, toUserId: inv.toUserId,
    from: publicUser(accountById(inv.fromUserId), viewer),
    fromName: (accountById(inv.fromUserId) || {}).displayName || '',
    createdAt: inv.createdAt
  };
}
async function handleInviteToRoom(req, res, roomId) {
  const me = requireAuth(req, res);
  if (!me) return;
  const room = db.rooms[roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  const body = await readJsonBody(req);
  const target = resolveTargetUser(body, null, me);
  if (target.error) return fail(res, target.status || 400, target.error, { candidates: target.candidates });
  if (!target.account) return fail(res, 404, 'الشخص غير موجود');
  if (target.account.id === me.id) return fail(res, 400, 'ما تقدر تدعو نفسك');
  if (blockedEither(me, target.account)) return fail(res, 403, 'ما تقدر تدعو هذا الشخص');
  let inv = db.invites.find(i => i.roomId === roomId && i.toUserId === target.account.id && i.status === 'pending');
  if (!inv) {
    inv = { id: newId('i'), roomId, roomName: room.name, fromUserId: me.id,
      toUserId: target.account.id, status: 'pending', createdAt: nowIso() };
    db.invites.push(inv);
    saveDb();
  }
  return sendJson(res, 201, { ok: true, invite: inviteView(inv, me) });
}
function handleIncomingInvites(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  const invites = db.invites
    .filter(i => i.toUserId === me.id && i.status === 'pending' && db.rooms[i.roomId])
    .sort((a,b) => String(b.createdAt).localeCompare(String(a.createdAt)))
    .map(i => inviteView(i, me));
  return sendJson(res, 200, { ok: true, invites });
}
async function handleInviteAction(req, res, inviteId, action) {
  const me = requireAuth(req, res);
  if (!me) return;
  await readJsonBody(req).catch(() => ({}));
  const inv = db.invites.find(i => i.id === inviteId) || null;
  if (!inv || inv.toUserId !== me.id) return fail(res, 404, 'الدعوة غير موجودة');
  const room = db.rooms[inv.roomId];
  if (!room) return fail(res, 404, 'الغرفة غير موجودة');
  if (inv.status !== 'pending') return fail(res, 409, 'الدعوة ما عادت معلقة');
  if (action === 'accept') {
    inv.status = 'accepted';
    room.members = room.members || [];
    if (!room.members.includes(me.id)) room.members.push(me.id);
  } else {
    inv.status = 'rejected';
  }
  saveDb();
  return sendJson(res, 200, { ok: true, invite: inviteView(inv, me), room: roomView(room, me) });
}
function handleNotifications(req, res) {
  const me = requireAuth(req, res);
  if (!me) return;
  pruneCalls();
  ensureRequestFields(me);
  const friendRequests = me.friendRequestsIn.map(id => accountById(id)).filter(Boolean)
    .map(a => publicUser(a, me));
  const invites = db.invites
    .filter(i => i.toUserId === me.id && i.status === 'pending' && db.rooms[i.roomId])
    .map(i => inviteView(i, me));
  const calls = db.calls
    .filter(c => c.calleeId === me.id && c.status === 'ringing')
    .map(c => callView(c, me));
  const unread = db.messages.filter(m => m.toUserId === me.id && !m.readAt);
  const bySender = new Map();
  for (const m of unread) {
    const e = bySender.get(m.fromUserId) || {
      user: publicUser(accountById(m.fromUserId), me), count: 0, lastMessage: null };
    e.count++;
    if (!e.lastMessage || String(m.createdAt) >= String(e.lastMessage.createdAt))
      e.lastMessage = messageView(m, me.id);
    bySender.set(m.fromUserId, e);
  }
  const messages = [...bySender.values()].filter(e => e.user);
  const count = friendRequests.length + invites.length + calls.length + unread.length;
  return sendJson(res, 200, { ok: true, count, friendRequests, invites, calls, messages });
}

// ---------- التوجيه ----------
const server = http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url, 'http://localhost');
    const p = url.pathname.replace(/\/+$/, '') || '/';
    const seg = p.split('/').filter(Boolean).map(s => { try { return decodeURIComponent(s); } catch (_) { return s; } });
    const method = req.method;

    if (method === 'OPTIONS') return sendJson(res, 200, { ok: true });
    if (method === 'GET' && (p === '/' || p === '/api/health')) {
      return sendJson(res, 200, {
        ok: true, status: 'ok', name: 'No Name server', version: 17,
        time: nowIso(), smtp: smtpReady ? 'مضبوط' : 'وضع تطوير (بدون إرسال بريد)'
      });
    }

    // حسابات
    if (method === 'POST' && (p === '/api/register' || p === '/api/login')
        && authRateLimited(req)) {
      return fail(res, 429, 'محاولات كثيرة، انتظر شوي وحاول مرة ثانية');
    }
    if (method === 'POST' && p === '/api/register') return await handleRegister(req, res);
    if (method === 'POST' && p === '/api/login') return await handleLogin(req, res);
    if (method === 'POST' && p === '/api/request-code') return await handleRequestCode(req, res);
    if (method === 'POST' && p === '/api/verify-code') return await handleVerifyCode(req, res);
    if (method === 'GET' && p === '/api/me') return handleMe(req, res);

    // ملف شخصي ومستخدمون (search قبل :id)
    if (method === 'GET' && p === '/api/profile') return handleGetProfile(req, res);
    if ((method === 'PUT' || method === 'POST') && p === '/api/profile') return await handleUpdateProfile(req, res);
    if (method === 'GET' && p === '/api/users/search') return handleSearchUsers(req, res, url);
    if (method === 'GET' && (p === '/api/users/suggested' || p === '/api/users')) {
      return handleSuggestedUsers(req, res, url);
    }
    if (method === 'GET' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'users' && seg[3] === 'social') {
      return handleUserSocial(req, res, seg[2]);
    }
    if (method === 'GET' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'users') {
      return handleGetUser(req, res, seg[2]);
    }

    // أصدقاء
    if (method === 'POST' && (p === '/api/friends' || p === '/api/friends/request')) return await handleAddFriend(req, res);
    if (method === 'GET' && p === '/api/friends') return handleListFriends(req, res);
    if (method === 'GET' && p === '/api/friends/requests') return handleListFriendRequests(req, res);
    if (method === 'POST' && p === '/api/friends/requests/accept') return await handleFriendRequestAction(req, res, 'accept');
    if (method === 'POST' && (p === '/api/friends/requests/reject' || p === '/api/friends/requests/cancel')) return await handleFriendRequestAction(req, res, 'reject');
    if (method === 'POST' && p === '/api/friends/remove') return await handleRemoveFriend(req, res, null);
    if (method === 'DELETE' && p === '/api/friends') return await handleRemoveFriend(req, res, null);
    if (method === 'POST' && p === '/api/block') return await handleBlock(req, res, false);
    if (method === 'POST' && (p === '/api/block/remove' || p === '/api/unblock')) return await handleBlock(req, res, true);
    if (method === 'GET' && p === '/api/blocked') return handleListBlocked(req, res);
    if (method === 'DELETE' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'friends') {
      return await handleRemoveFriend(req, res, seg[2]);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'friends' && seg[3] === 'remove') {
      return await handleRemoveFriend(req, res, seg[2]);
    }

    // غرف صوتية (search قبل :id)
    if (method === 'POST' && p === '/api/rooms') return await handleCreateRoom(req, res);
    if (method === 'GET' && (p === '/api/rooms' || p === '/api/rooms/search')) return handleSearchRooms(req, res, url);
    if (method === 'GET' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'rooms') {
      return handleGetRoom(req, res, seg[2]);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'rooms' && seg[3] === 'join') {
      return await handleJoinRoom(req, res, seg[2]);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'rooms' && seg[3] === 'leave') {
      return await handleLeaveRoom(req, res, seg[2]);
    }
    if (method === 'DELETE' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'rooms') {
      return handleDeleteRoom(req, res, seg[2]);
    }


    if (seg.length === 4 && seg[0] === 'api' && seg[1] === 'rooms' && seg[3] === 'messages' &&
        (method === 'GET' || method === 'POST')) {
      return await handleRoomMessages(req, res, seg[2]);
    }
    if (seg.length === 4 && seg[0] === 'api' && seg[1] === 'rooms' && seg[3] === 'poll' &&
        (method === 'GET' || method === 'POST')) {
      return await handleRoomPoll(req, res, seg[2], 'create');
    }
    if (method === 'POST' && seg.length === 5 && seg[0] === 'api' && seg[1] === 'rooms' &&
        seg[3] === 'poll' && ['vote','end'].includes(seg[4])) {
      return await handleRoomPoll(req, res, seg[2], seg[4]);
    }

    // فيديو (search قبل :id)
    if (method === 'POST' && p === '/api/videos') return handleUploadVideo(req, res, url);
    if (method === 'GET' && p === '/api/videos') return handleListVideos(req, res);
    if (method === 'GET' && p === '/api/videos/search') return handleSearchVideos(req, res, url);
    if ((method === 'GET' || method === 'HEAD') && seg.length === 4 && seg[0] === 'api' && seg[1] === 'videos' && seg[3] === 'file') {
      return handleVideoFile(req, res, seg[2]);
    }
    if (method === 'GET' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'videos') {
      return handleGetVideo(req, res, seg[2]);
    }
    if (method === 'DELETE' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'videos') {
      return handleDeleteVideo(req, res, seg[2]);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'videos' && seg[3] === 'like') {
      return await handleVideoLike(req, res, seg[2]);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'videos' && seg[3] === 'comments') {
      return await handleVideoComment(req, res, seg[2]);
    }


    // إشارات الاتصال الخاص
    if (method === 'POST' && p === '/api/calls') return await handleStartCall(req, res);
    if (method === 'GET' && p === '/api/calls/incoming') return handleIncomingCalls(req, res);
    if (method === 'GET' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'calls') {
      return handleGetCall(req, res, seg[2]);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'calls' &&
        ['accept','reject','end'].includes(seg[3])) {
      return await handleCallAction(req, res, seg[2], seg[3]);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'calls' && seg[3] === 'signal') {
      return await handleCallSignal(req, res, seg[2]);
    }
    if (method === 'GET' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'calls' && seg[3] === 'signals') {
      return handleCallSignals(req, res, seg[2], url);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'rooms' && seg[3] === 'voice') {
      return await handleRoomVoicePresence(req, res, seg[2]);
    }
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'rooms' && seg[3] === 'signal') {
      return await handleRoomSignal(req, res, seg[2]);
    }
    if (method === 'GET' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'rooms' && seg[3] === 'signals') {
      return handleRoomSignals(req, res, seg[2], url);
    }


    // دعوات الغرف والإشعارات
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'rooms' && seg[3] === 'invite') {
      return await handleInviteToRoom(req, res, seg[2]);
    }
    if (method === 'GET' && p === '/api/invites/incoming') return handleIncomingInvites(req, res);
    if (method === 'POST' && seg.length === 4 && seg[0] === 'api' && seg[1] === 'invites' &&
        ['accept','reject'].includes(seg[3])) {
      return await handleInviteAction(req, res, seg[2], seg[3]);
    }
    if (method === 'GET' && p === '/api/notifications') return handleNotifications(req, res);

    // حالات 24 ساعة
    if (method === 'POST' && p === '/api/stories') return await handleCreateStory(req, res, url);
    if (method === 'GET' && p === '/api/stories') return handleListStories(req, res);
    if ((method === 'GET' || method === 'HEAD') && seg.length === 4 && seg[0] === 'api' && seg[1] === 'stories' && seg[3] === 'file') {
      return handleStoryFile(req, res, seg[2], url);
    }
    if (method === 'DELETE' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'stories') {
      return handleDeleteStory(req, res, seg[2]);
    }


    // المستودع الخاص (أرقام + صور/فيديوهات صاحب الحساب فقط)
    if (method === 'GET' && p === '/api/vault') return handleVaultList(req, res);
    if (method === 'GET' && p === '/api/vault/contacts') return handleVaultContacts(req, res, url);
    if (method === 'POST' && p === '/api/vault/contacts') return await handleVaultAddContact(req, res);
    if (method === 'POST' && (p === '/api/vault/contacts/import' || p === '/api/vault/import')) {
      return await handleVaultImportContacts(req, res);
    }
    if ((method === 'PUT' || method === 'POST') && seg.length === 4 &&
        seg[0] === 'api' && seg[1] === 'vault' && seg[2] === 'contacts') {
      return await handleVaultUpdateContact(req, res, seg[3]);
    }
    if (method === 'DELETE' && seg.length === 4 &&
        seg[0] === 'api' && seg[1] === 'vault' && seg[2] === 'contacts') {
      return handleVaultDeleteContact(req, res, seg[3]);
    }
    if (method === 'GET' && p === '/api/vault/export') return handleVaultExport(req, res);
    if (method === 'POST' && p === '/api/vault/media') return handleVaultUploadMedia(req, res, url);
    if ((method === 'GET' || method === 'HEAD') && seg.length === 5 &&
        seg[0] === 'api' && seg[1] === 'vault' && seg[2] === 'media' && seg[4] === 'file') {
      return handleVaultMediaFile(req, res, seg[3]);
    }
    if (method === 'DELETE' && seg.length === 4 &&
        seg[0] === 'api' && seg[1] === 'vault' && seg[2] === 'media') {
      return handleVaultDeleteMedia(req, res, seg[3]);
    }

    // رسائل خاصة
    if (method === 'POST' && p === '/api/messages/voice') return handleUploadVoiceMessage(req, res, url);
    if (method === 'GET' && seg.length === 5 && seg[0] === 'api' && seg[1] === 'messages' &&
        seg[2] === 'voice' && seg[4] === 'file') return handleVoiceMessageFile(req, res, seg[3]);
    if (method === 'POST' && p === '/api/messages/typing') return await handleTyping(req, res);
    if (method === 'POST' && p === '/api/messages/react') return await handleReactMessage(req, res);
    if (method === 'POST' && p === '/api/messages/edit') return await handleEditMessage(req, res);
    if (method === 'POST' && p === '/api/messages/delete') return await handleDeleteMessage(req, res);
    if (method === 'POST' && p === '/api/messages') return await handleSendMessage(req, res);
    if (method === 'GET' && p === '/api/messages') return handleListConversations(req, res);
    if (method === 'GET' && seg.length === 3 && seg[0] === 'api' && seg[1] === 'messages') {
      return handleGetConversation(req, res, seg[2]);
    }

    return fail(res, 404, 'غير موجود');
  } catch (e) {
    if (e && e.status) return fail(res, e.status, e.message);
    console.error(e);
    if (!res.headersSent) return fail(res, 500, 'صارت مشكلة في الخادم، حاول مرة ثانية');
  }
});

server.keepAliveTimeout = 65000;
server.headersTimeout = 66000;
server.listen(PORT, '0.0.0.0', () => {
  console.log('خادم No Name شغال على المنفذ ' + PORT);
  console.log(smtpReady
    ? 'إرسال البريد مضبوط عبر SMTP'
    : 'تنبيه: SMTP غير مضبوط — وضع تطوير، الأكواد تطبع هنا فقط ولا توصل للبريد');
});
