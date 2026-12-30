const express = require('express');
const cors = require('cors');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const app = express();
const PORT = process.env.PORT || 3000;
const DATA_FILE = path.join(__dirname, 'data.json');
const SESSION_TTL_MS = 7 * 24 * 60 * 60 * 1000; // 7 days

const VALID_STATUSES = ['Active', 'Reviewed', 'Flagged', 'Whitelisted'];
const VALID_RISK_LEVELS = ['Low', 'Medium', 'High', 'Critical'];

app.use(cors());
app.use(express.json({ limit: '1mb' }));

// ============================================================================
// Password Hashing & Token Utilities (Node built-in crypto)
// ============================================================================

function hashPassword(password, salt = crypto.randomBytes(16).toString('hex')) {
  const derivedKey = crypto.scryptSync(password, salt, 64).toString('hex');
  return { salt, passwordHash: derivedKey };
}

function verifyPassword(password, salt, expectedHash) {
  const derivedKey = crypto.scryptSync(password, salt, 64);
  const expectedBuffer = Buffer.from(expectedHash, 'hex');
  if (derivedKey.length !== expectedBuffer.length) return false;
  return crypto.timingSafeEqual(derivedKey, expectedBuffer);
}

function generateId(prefix) {
  return `${prefix}_${crypto.randomBytes(8).toString('hex')}`;
}

function generateSessionToken() {
  return crypto.randomBytes(32).toString('hex');
}

function sanitizeUser(user) {
  return {
    id: user.id,
    name: user.name,
    email: user.email,
    createdAt: user.createdAt
  };
}

// ============================================================================
// URL Validation & Phishing Risk Analysis Engine
// ============================================================================

const SUSPICIOUS_TLDS = new Set([
  'xyz', 'top', 'tk', 'ml', 'ga', 'cf', 'gq', 'pw', 'buzz', 'click',
  'work', 'support', 'zip', 'mov', 'country', 'kim', 'men', 'loan',
  'download', 'stream', 'racing', 'win', 'bid', 'trade', 'date', 'review',
  'info', 'ru', 'cn', 'su', 'cc'
]);

const URL_SHORTENERS = new Set([
  'bit.ly', 'tinyurl.com', 't.co', 'goo.gl', 'ow.ly', 'is.gd', 'buff.ly',
  'rebrand.ly', 'cutt.ly', 'shorturl.at', 'rb.gy', 'tiny.cc', 'v.gd'
]);

const MONITORED_BRANDS = [
  { brand: 'paypal', officialDomains: ['paypal.com', 'paypal.me'] },
  { brand: 'google', officialDomains: ['google.com', 'googleapis.com', 'googleusercontent.com', 'gmail.com'] },
  { brand: 'microsoft', officialDomains: ['microsoft.com', 'live.com', 'office.com', 'outlook.com', 'microsoftonline.com'] },
  { brand: 'apple', officialDomains: ['apple.com', 'icloud.com'] },
  { brand: 'amazon', officialDomains: ['amazon.com', 'amazon.in', 'amazon.co.uk', 'aws.amazon.com'] },
  { brand: 'netflix', officialDomains: ['netflix.com'] },
  { brand: 'facebook', officialDomains: ['facebook.com', 'fb.com'] },
  { brand: 'instagram', officialDomains: ['instagram.com'] },
  { brand: 'linkedin', officialDomains: ['linkedin.com'] },
  { brand: 'dropbox', officialDomains: ['dropbox.com'] },
  { brand: 'chase', officialDomains: ['chase.com'] },
  { brand: 'wellsfargo', officialDomains: ['wellsfargo.com'] },
  { brand: 'bankofamerica', officialDomains: ['bankofamerica.com'] },
  { brand: 'dhl', officialDomains: ['dhl.com'] },
  { brand: 'fedex', officialDomains: ['fedex.com'] },
  { brand: 'coinbase', officialDomains: ['coinbase.com'] },
  { brand: 'binance', officialDomains: ['binance.com'] },
  { brand: 'whatsapp', officialDomains: ['whatsapp.com'] },
  { brand: 'steam', officialDomains: ['steampowered.com', 'steamcommunity.com'] },
  { brand: 'office365', officialDomains: ['office.com', 'microsoft.com', 'office365.com'] }
];

const PHISHING_KEYWORDS = [
  'login', 'signin', 'sign-in', 'log-in', 'verify', 'verification', 'secure',
  'security', 'account', 'update', 'confirm', 'banking', 'wallet', 'password',
  'credential', 'suspend', 'suspended', 'unlock', 'billing', 'invoice', 'urgent',
  'recover', 'recovery', 'authenticate', 'webscr', 'cmd', 'bonus', 'claim',
  'giftcard', 'prize', 'validate', 'reactivate', 'kyc', 'support-desk'
];

const REDIRECT_PARAMS = ['redirect', 'url', 'next', 'return', 'returnurl', 'goto', 'continue', 'dest', 'target'];
const RISKY_EXTENSIONS = ['.exe', '.scr', '.bat', '.cmd', '.msi', '.apk', '.vbs', '.js', '.zip', '.rar', '.php'];

function normalizeLeetspeak(str) {
  return str
    .toLowerCase()
    .replace(/0/g, 'o')
    .replace(/1/g, 'l')
    .replace(/3/g, 'e')
    .replace(/4/g, 'a')
    .replace(/5/g, 's')
    .replace(/7/g, 't')
    .replace(/@/g, 'a')
    .replace(/\$/g, 's');
}

function isIPv4(hostname) {
  const parts = hostname.split('.');
  if (parts.length !== 4) return false;
  return parts.every((part) => /^\d+$/.test(part) && Number(part) >= 0 && Number(part) <= 255);
}

function isIPv6(hostname) {
  return hostname.startsWith('[') && hostname.endsWith(']') && hostname.includes(':');
}

function getRootDomain(hostname) {
  const clean = hostname.toLowerCase().replace(/\.$/, '');
  const parts = clean.split('.');
  if (parts.length <= 2) return clean;
  const secondLevelCcTlds = new Set(['co.uk', 'org.uk', 'com.au', 'co.in', 'net.in', 'org.in', 'co.jp', 'com.br']);
  const lastTwo = parts.slice(-2).join('.');
  if (secondLevelCcTlds.has(lastTwo) && parts.length >= 3) {
    return parts.slice(-3).join('.');
  }
  return lastTwo;
}

function validateAndParseUrl(rawInput) {
  if (typeof rawInput !== 'string') {
    return { valid: false, error: 'URL must be a text string.' };
  }

  const trimmed = rawInput.trim();
  if (!trimmed) {
    return { valid: false, error: 'Please enter a URL to analyze.' };
  }

  if (trimmed.length > 2048) {
    return { valid: false, error: 'URL exceeds the maximum allowed length of 2,048 characters.' };
  }

  if (/\s/.test(trimmed)) {
    return { valid: false, error: 'URL cannot contain spaces or whitespace characters.' };
  }

  if (/^(javascript|data|vbscript|file|ftp):/i.test(trimmed)) {
    return { valid: false, error: 'Only http:// and https:// URLs are supported for analysis.' };
  }

  let candidate = trimmed;
  if (!/^https?:\/\//i.test(candidate)) {
    return { valid: false, error: 'URL must start with http:// or https://' };
  }

  let parsed;
  try {
    parsed = new URL(candidate);
  } catch {
    return { valid: false, error: 'Invalid URL format. Example: https://example.com/login' };
  }

  if (parsed.protocol !== 'http:' && parsed.protocol !== 'https:') {
    return { valid: false, error: 'Only http:// and https:// protocols are supported.' };
  }

  const hostname = parsed.hostname.toLowerCase();
  if (!hostname || (!hostname.includes('.') && hostname !== 'localhost' && !isIPv6(hostname))) {
    return { valid: false, error: 'URL must include a valid domain name or IP address.' };
  }

  if (/^\.|\.$|\.\./.test(hostname)) {
    return { valid: false, error: 'URL contains a malformed hostname.' };
  }

  return { valid: true, parsed, original: trimmed };
}

function analyzeUrl(rawInput) {
  const validation = validateAndParseUrl(rawInput);
  if (!validation.valid) {
    const err = new Error(validation.error);
    err.statusCode = 400;
    throw err;
  }

  const { parsed, original } = validation;
  const hostname = parsed.hostname.toLowerCase();
  const rootDomain = getRootDomain(hostname);
  const fullLower = original.toLowerCase();
  const pathAndQuery = `${parsed.pathname}${parsed.search}`.toLowerCase();

  let score = 0;
  const findings = [];
  const recommendationSet = new Set();

  function addFinding(code, title, severity, points, detail, recommendation) {
    score += points;
    findings.push({ code, title, severity, points, detail });
    if (recommendation) {
      recommendationSet.add(recommendation);
    }
  }

  // 1. Protocol Check (HTTP vs HTTPS)
  if (parsed.protocol === 'http:') {
    addFinding(
      'INSECURE_HTTP',
      'Unencrypted HTTP Protocol',
      'Medium',
      15,
      'The URL transmits data over plain HTTP without TLS/SSL encryption.',
      'Do not enter credentials, payment details, or personal data on non-HTTPS pages.'
    );
  }

  // 2. Raw IP Address Host
  if (isIPv4(hostname) || isIPv6(hostname)) {
    addFinding(
      'RAW_IP_HOST',
      'Direct IP Address Used Instead of Domain',
      'High',
      30,
      `Host "${hostname}" is a raw IP address, commonly used to evade domain-based reputation filters.`,
      'Avoid visiting direct IP links unless you explicitly own or manage the target server.'
    );
  }

  // 3. Embedded Credentials / '@' Obfuscation
  if (parsed.username || parsed.password || original.includes('@')) {
    addFinding(
      'AT_SYMBOL_OBFUSCATION',
      'Embedded "@" Credential Obfuscation',
      'High',
      25,
      'An "@" symbol in a URL can mask the real destination host by placing a decoy domain before the "@".',
      'Inspect the actual host after the "@" symbol and treat the link as deceptive.'
    );
  }

  // 4. Punycode / IDN Homograph Attack
  if (hostname.includes('xn--')) {
    addFinding(
      'PUNYCODE_HOMOGRAPH',
      'Punycode / IDN Homograph Pattern',
      'High',
      25,
      'The domain uses Punycode ("xn--"), which attackers often leverage to mimic legitimate brand characters.',
      'Verify the domain spelling carefully and navigate directly to the official website manually.'
    );
  }

  // 5. URL Shortener Detection
  if (URL_SHORTENERS.has(hostname) || URL_SHORTENERS.has(rootDomain)) {
    addFinding(
      'URL_SHORTENER',
      'Obfuscated Shortened URL',
      'Medium',
      20,
      `Domain "${rootDomain}" is a URL shortening service that conceals the final landing destination.`,
      'Expand shortened links using a trusted preview tool before opening them.'
    );
  }

  // 6. Suspicious TLD Check
  if (!isIPv4(hostname) && !isIPv6(hostname)) {
    const tld = hostname.split('.').pop();
    if (SUSPICIOUS_TLDS.has(tld)) {
      addFinding(
        'SUSPICIOUS_TLD',
        'High-Abuse Top-Level Domain (TLD)',
        'Medium',
        18,
        `The ".${tld}" TLD has a statistically elevated incidence of disposable phishing campaigns.`,
        'Independently confirm the sender and domain ownership before trusting this TLD.'
      );
    }
  }

  // 7. Brand Impersonation / Typosquatting Check
  const normalizedHost = normalizeLeetspeak(hostname);
  const normalizedFull = normalizeLeetspeak(`${hostname}${parsed.pathname}`);
  let brandMatched = null;
  let brandMatchLocation = null;

  for (const entry of MONITORED_BRANDS) {
    const isOfficial = entry.officialDomains.some(
      (official) => hostname === official || hostname.endsWith(`.${official}`)
    );
    if (isOfficial) continue;

    if (normalizedHost.includes(entry.brand)) {
      brandMatched = entry.brand;
      brandMatchLocation = 'hostname';
      break;
    }
    if (normalizedFull.includes(entry.brand)) {
      brandMatched = entry.brand;
      brandMatchLocation = 'path';
      break;
    }
  }

  if (brandMatched) {
    const pts = brandMatchLocation === 'hostname' ? 30 : 18;
    addFinding(
      'BRAND_IMPERSONATION',
      `Potential "${brandMatched}" Brand Impersonation`,
      brandMatchLocation === 'hostname' ? 'Critical' : 'High',
      pts,
      `Brand keyword "${brandMatched}" appears in the ${brandMatchLocation}, but "${rootDomain}" is not an official ${brandMatched} domain.`,
      `Do not sign in here. Manually type the official ${brandMatched} website into your browser instead.`
    );
  }

  // 8. Excessive Subdomains
  if (!isIPv4(hostname) && !isIPv6(hostname)) {
    const dotCount = (hostname.match(/\./g) || []).length;
    if (dotCount >= 4) {
      addFinding(
        'EXCESSIVE_SUBDOMAINS',
        'Excessive Subdomain Nesting',
        'Medium',
        15,
        `Hostname contains ${dotCount} dots (${dotCount + 1} labels), a common technique to push a deceptive domain out of view.`,
        'Focus on the rightmost root domain before the first single slash to identify the real host.'
      );
    } else if (dotCount === 3 && !hostname.startsWith('www.')) {
      addFinding(
        'MULTI_SUBDOMAIN',
        'Multiple Subdomain Levels',
        'Low',
        7,
        `Hostname uses ${dotCount + 1} domain labels ("${hostname}").`,
        'Verify that the root domain matches the expected organization.'
      );
    }
  }

  // 9. Excessive Hyphens in Hostname
  const hyphenCount = (hostname.match(/-/g) || []).length;
  if (hyphenCount >= 2) {
    addFinding(
      'EXCESSIVE_HYPHENS',
      'Multiple Hyphens in Domain Name',
      'Medium',
      hyphenCount >= 3 ? 14 : 9,
      `Hostname contains ${hyphenCount} hyphens, often seen in auto-generated lookalike phishing domains.`,
      'Legitimate organizations rarely stack multiple hyphens in primary authentication domains.'
    );
  }

  // 10. Excessive URL Length
  if (original.length > 120) {
    addFinding(
      'VERY_LONG_URL',
      'Abnormally Long URL',
      'Medium',
      12,
      `URL length is ${original.length} characters, which can obscure malicious parameters or redirects.`,
      'Inspect query parameters carefully before clicking lengthy links.'
    );
  } else if (original.length > 75) {
    addFinding(
      'LONG_URL',
      'Extended URL Length',
      'Low',
      6,
      `URL length is ${original.length} characters (above typical 75-character baseline).`,
      'Double-check the destination domain and query string.'
    );
  }

  // 11. Non-Standard Port
  if (parsed.port && parsed.port !== '80' && parsed.port !== '443') {
    addFinding(
      'NON_STANDARD_PORT',
      'Non-Standard Network Port',
      'Medium',
      12,
      `URL targets non-standard port :${parsed.port}, unusual for consumer-facing web applications.`,
      'Be cautious of login pages hosted on unusual port numbers.'
    );
  }

  // 12. Double Slash Obfuscation in Path
  if (parsed.pathname.includes('//')) {
    addFinding(
      'PATH_DOUBLE_SLASH',
      'Double-Slash ("//") in URL Path',
      'Medium',
      10,
      'Extra "//" sequences in the path are frequently used to disguise embedded redirects.',
      'Avoid following URLs that contain nested or malformed path separators.'
    );
  }

  // 13. Open Redirect Query Parameters
  const matchedRedirectParams = [];
  for (const [key, value] of parsed.searchParams.entries()) {
    const keyLower = key.toLowerCase();
    const valLower = value.toLowerCase();
    if (
      REDIRECT_PARAMS.includes(keyLower) &&
      (valLower.startsWith('http://') || valLower.startsWith('https://') || valLower.startsWith('//'))
    ) {
      matchedRedirectParams.push(key);
    }
  }
  if (matchedRedirectParams.length > 0) {
    addFinding(
      'OPEN_REDIRECT_PARAM',
      'External Redirect Parameter Detected',
      'High',
      16,
      `Query parameter(s) [${matchedRedirectParams.join(', ')}] point to an external URL destination.`,
      'Confirm both the initial domain and the redirect target before proceeding.'
    );
  }

  // 14. Suspicious Phishing Keywords
  const matchedKeywords = PHISHING_KEYWORDS.filter((kw) => {
    const pattern = new RegExp(`(^|[^a-z0-9])${kw}([^a-z0-9]|$)`, 'i');
    return pattern.test(hostname) || pattern.test(pathAndQuery);
  });

  if (matchedKeywords.length > 0) {
    const inHost = matchedKeywords.some((kw) => hostname.includes(kw));
    const keywordPoints = Math.min(20, matchedKeywords.length * (inHost ? 7 : 5));
    addFinding(
      'PHISHING_KEYWORDS',
      'Sensitive Credential / Urgency Keywords',
      keywordPoints >= 14 ? 'High' : 'Low',
      keywordPoints,
      `Detected sensitive terms: ${matchedKeywords.slice(0, 6).join(', ')}.`,
      'Always verify the authenticity of login, billing, or account-recovery prompts out-of-band.'
    );
  }

  // 15. Heavy Percent-Encoding Obfuscation
  const encodedMatches = original.match(/%[0-9a-f]{2}/gi) || [];
  if (encodedMatches.length >= 6) {
    addFinding(
      'HEAVY_ENCODING',
      'Heavy URL Percent-Encoding',
      'Medium',
      10,
      `Found ${encodedMatches.length} percent-encoded byte sequences, potentially hiding payload strings.`,
      'Decode obfuscated URLs in an isolated environment before visiting.'
    );
  }

  // 16. Risky File Extension in Path
  const lowerPath = parsed.pathname.toLowerCase();
  const riskyExt = RISKY_EXTENSIONS.find((ext) => lowerPath.endsWith(ext));
  if (riskyExt) {
    const isExecutable = riskyExt !== '.php';
    addFinding(
      'RISKY_EXTENSION',
      isExecutable ? `Downloadable Executable / Archive (${riskyExt})` : 'Dynamic PHP Endpoint in Suspicious Context',
      isExecutable ? 'High' : 'Low',
      isExecutable ? 20 : 6,
      `URL path ends with "${riskyExt}".`,
      isExecutable
        ? 'Never download or execute files from unverified URLs.'
        : 'Confirm the site identity before submitting forms to direct script endpoints.'
    );
  }

  // Clamp score 0..100
  score = Math.max(0, Math.min(100, Math.round(score)));

  let riskLevel = 'Low';
  if (score >= 80) {
    riskLevel = 'Critical';
  } else if (score >= 55) {
    riskLevel = 'High';
  } else if (score >= 25) {
    riskLevel = 'Medium';
  }

  // Default tailored recommendations
  if (riskLevel === 'Low' && findings.length === 0) {
    recommendationSet.add('No common phishing URL heuristics were triggered. Standard browsing caution still applies.');
    recommendationSet.add('Verify the browser padlock certificate and sender authenticity before entering sensitive data.');
  } else if (riskLevel === 'Critical' || riskLevel === 'High') {
    recommendationSet.add('Block or quarantine this URL immediately and report it to your security team.');
    recommendationSet.add('If you already submitted credentials on this page, change your password and enable MFA immediately.');
  } else if (riskLevel === 'Medium') {
    recommendationSet.add('Proceed with caution—verify the source via an independent channel before opening.');
  }

  return {
    url: original,
    normalizedUrl: parsed.href,
    hostname,
    rootDomain,
    protocol: parsed.protocol.replace(':', ''),
    riskScore: score,
    riskLevel,
    findings,
    recommendations: Array.from(recommendationSet)
  };
}

// ============================================================================
// JSON File Persistence (Users, URL_Analysis, Sessions)
// ============================================================================

function createInitialData() {
  const demoUserId = 'usr_demo0000000001';
  const { salt, passwordHash } = hashPassword('Demo@1234');
  const now = Date.now();

  const sampleInputs = [
    {
      url: 'http://paypal.com.security-verify-account.xyz/login@confirm//auth?redirect=http://evil-host.tk',
      status: 'Flagged',
      notes: 'Reported from finance inbox phishing campaign.',
      offsetMs: 1000 * 60 * 18
    },
    {
      url: 'http://192.168.45.12:8080/update-billing/verify.php',
      status: 'Active',
      notes: 'Suspicious direct IP invoice link.',
      offsetMs: 1000 * 60 * 75
    },
    {
      url: 'http://bit.ly/3xClaimBonus',
      status: 'Reviewed',
      notes: 'Shortened promotional link sent via SMS.',
      offsetMs: 1000 * 60 * 190
    },
    {
      url: 'https://xn--micros0ft-login-support.top/account/unlock',
      status: 'Flagged',
      notes: 'Punycode + typosquatted brand spoof.',
      offsetMs: 1000 * 60 * 420
    },
    {
      url: 'https://github.com/nodejs/express',
      status: 'Whitelisted',
      notes: 'Official open-source repository verified safe.',
      offsetMs: 1000 * 60 * 900
    }
  ];

  const urlAnalyses = sampleInputs.map((item, idx) => {
    const result = analyzeUrl(item.url);
    const ts = new Date(now - item.offsetMs).toISOString();
    return {
      id: `anl_sample0000000${idx + 1}`,
      userId: demoUserId,
      ...result,
      status: item.status,
      notes: item.notes,
      analyzedAt: ts,
      updatedAt: ts
    };
  });

  return {
    users: [
      {
        id: demoUserId,
        name: 'Alex Morgan (Demo Analyst)',
        email: 'demo@phishguard.io',
        salt,
        passwordHash,
        createdAt: new Date(now - 1000 * 60 * 60 * 24 * 5).toISOString()
      }
    ],
    url_analyses: urlAnalyses,
    sessions: []
  };
}

function initializeDatabase() {
  if (!fs.existsSync(DATA_FILE)) {
    const seed = createInitialData();
    fs.writeFileSync(DATA_FILE, JSON.stringify(seed, null, 2), 'utf8');
    return;
  }
  try {
    const raw = fs.readFileSync(DATA_FILE, 'utf8');
    const parsed = JSON.parse(raw);
    if (!Array.isArray(parsed.users) || !Array.isArray(parsed.url_analyses) || !Array.isArray(parsed.sessions)) {
      throw new Error('Malformed data store');
    }
  } catch {
    const seed = createInitialData();
    fs.writeFileSync(DATA_FILE, JSON.stringify(seed, null, 2), 'utf8');
  }
}

function readDatabase() {
  try {
    const raw = fs.readFileSync(DATA_FILE, 'utf8');
    const data = JSON.parse(raw);
    return {
      users: Array.isArray(data.users) ? data.users : [],
      url_analyses: Array.isArray(data.url_analyses) ? data.url_analyses : [],
      sessions: Array.isArray(data.sessions) ? data.sessions : []
    };
  } catch {
    const seed = createInitialData();
    writeDatabase(seed);
    return seed;
  }
}

function writeDatabase(data) {
  const tempFile = `${DATA_FILE}.tmp`;
  fs.writeFileSync(tempFile, JSON.stringify(data, null, 2), 'utf8');
  fs.renameSync(tempFile, DATA_FILE);
}

initializeDatabase();

// ============================================================================
// Authentication Middleware
// ============================================================================

function requireAuth(req, res, next) {
  const authHeader = req.headers.authorization || '';
  if (!authHeader.startsWith('Bearer ')) {
    return res.status(401).json({ error: 'Authentication required. Please log in.' });
  }

  const token = authHeader.slice(7).trim();
  if (!token) {
    return res.status(401).json({ error: 'Invalid authentication token.' });
  }

  const db = readDatabase();
  const now = Date.now();

  // Clean expired sessions opportunistically
  const validSessions = db.sessions.filter((s) => new Date(s.expiresAt).getTime() > now);
  if (validSessions.length !== db.sessions.length) {
    db.sessions = validSessions;
    writeDatabase(db);
  }

  const session = db.sessions.find((s) => s.token === token);
  if (!session) {
    return res.status(401).json({ error: 'Session expired or invalid. Please log in again.' });
  }

  const user = db.users.find((u) => u.id === session.userId);
  if (!user) {
    return res.status(401).json({ error: 'User account not found.' });
  }

  req.user = user;
  req.sessionToken = token;
  next();
}

// ============================================================================
// Health Endpoint
// ============================================================================

app.get('/health', (req, res) => {
  res.json({ status: 'ok' });
});

// ============================================================================
// Authentication Routes
// ============================================================================

app.post('/api/auth/register', (req, res) => {
  const { name, email, password } = req.body || {};

  const trimmedName = typeof name === 'string' ? name.trim() : '';
  const normalizedEmail = typeof email === 'string' ? email.trim().toLowerCase() : '';
  const rawPassword = typeof password === 'string' ? password : '';

  if (trimmedName.length < 2 || trimmedName.length > 80) {
    return res.status(400).json({ error: 'Full name must be between 2 and 80 characters.' });
  }

  if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(normalizedEmail)) {
    return res.status(400).json({ error: 'Please provide a valid email address.' });
  }

  if (rawPassword.length < 6 || rawPassword.length > 128) {
    return res.status(400).json({ error: 'Password must be at least 6 characters long.' });
  }

  const db = readDatabase();
  const existing = db.users.find((u) => u.email === normalizedEmail);
  if (existing) {
    return res.status(409).json({ error: 'An account with this email already exists.' });
  }

  const { salt, passwordHash } = hashPassword(rawPassword);
  const newUser = {
    id: generateId('usr'),
    name: trimmedName,
    email: normalizedEmail,
    salt,
    passwordHash,
    createdAt: new Date().toISOString()
  };

  const token = generateSessionToken();
  const session = {
    token,
    userId: newUser.id,
    createdAt: new Date().toISOString(),
    expiresAt: new Date(Date.now() + SESSION_TTL_MS).toISOString()
  };

  db.users.push(newUser);
  db.sessions.push(session);
  writeDatabase(db);

  return res.status(201).json({
    token,
    user: sanitizeUser(newUser)
  });
});

app.post('/api/auth/login', (req, res) => {
  const { email, password } = req.body || {};
  const normalizedEmail = typeof email === 'string' ? email.trim().toLowerCase() : '';
  const rawPassword = typeof password === 'string' ? password : '';

  if (!normalizedEmail || !rawPassword) {
    return res.status(400).json({ error: 'Email and password are required.' });
  }

  const db = readDatabase();
  const user = db.users.find((u) => u.email === normalizedEmail);

  if (!user || !verifyPassword(rawPassword, user.salt, user.passwordHash)) {
    return res.status(401).json({ error: 'Invalid email or password.' });
  }

  const token = generateSessionToken();
  const session = {
    token,
    userId: user.id,
    createdAt: new Date().toISOString(),
    expiresAt: new Date(Date.now() + SESSION_TTL_MS).toISOString()
  };

  db.sessions.push(session);
  writeDatabase(db);

  return res.json({
    token,
    user: sanitizeUser(user)
  });
});

app.post('/api/auth/logout', requireAuth, (req, res) => {
  const db = readDatabase();
  db.sessions = db.sessions.filter((s) => s.token !== req.sessionToken);
  writeDatabase(db);
  return res.json({ message: 'Logged out securely.' });
});

app.get('/api/auth/me', requireAuth, (req, res) => {
  return res.json({ user: sanitizeUser(req.user) });
});

// ============================================================================
// URL Analysis CRUD Routes (Protected & Scoped to Authenticated User)
// ============================================================================

app.post('/api/analyses', requireAuth, (req, res) => {
  const { url, notes } = req.body || {};

  let result;
  try {
    result = analyzeUrl(url);
  } catch (err) {
    return res.status(err.statusCode || 400).json({ error: err.message });
  }

  const cleanNotes = typeof notes === 'string' ? notes.trim().slice(0, 500) : '';
  const nowIso = new Date().toISOString();
  const defaultStatus = result.riskLevel === 'Critical' || result.riskLevel === 'High' ? 'Flagged' : 'Active';

  const record = {
    id: generateId('anl'),
    userId: req.user.id,
    ...result,
    status: defaultStatus,
    notes: cleanNotes,
    analyzedAt: nowIso,
    updatedAt: nowIso
  };

  const db = readDatabase();
  db.url_analyses.unshift(record);
  writeDatabase(db);

  return res.status(201).json({ analysis: record });
});

app.get('/api/analyses', requireAuth, (req, res) => {
  const { search = '', riskLevel = 'All', status = 'All' } = req.query;

  const db = readDatabase();
  const userRecords = db.url_analyses
    .filter((item) => item.userId === req.user.id)
    .sort((a, b) => new Date(b.analyzedAt).getTime() - new Date(a.analyzedAt).getTime());

  // Compute summary stats across all of this user's records
  const stats = {
    total: userRecords.length,
    critical: userRecords.filter((r) => r.riskLevel === 'Critical').length,
    high: userRecords.filter((r) => r.riskLevel === 'High').length,
    medium: userRecords.filter((r) => r.riskLevel === 'Medium').length,
    low: userRecords.filter((r) => r.riskLevel === 'Low').length,
    averageScore:
      userRecords.length > 0
        ? Math.round(userRecords.reduce((acc, r) => acc + r.riskScore, 0) / userRecords.length)
        : 0
  };

  let filtered = userRecords;

  if (riskLevel && riskLevel !== 'All' && VALID_RISK_LEVELS.includes(riskLevel)) {
    filtered = filtered.filter((item) => item.riskLevel === riskLevel);
  }

  if (status && status !== 'All' && VALID_STATUSES.includes(status)) {
    filtered = filtered.filter((item) => item.status === status);
  }

  const query = typeof search === 'string' ? search.trim().toLowerCase() : '';
  if (query) {
    filtered = filtered.filter(
      (item) =>
        item.url.toLowerCase().includes(query) ||
        item.hostname.toLowerCase().includes(query) ||
        (item.notes && item.notes.toLowerCase().includes(query))
    );
  }

  return res.json({
    analyses: filtered,
    stats
  });
});

app.get('/api/analyses/:id', requireAuth, (req, res) => {
  const db = readDatabase();
  const record = db.url_analyses.find(
    (item) => item.id === req.params.id && item.userId === req.user.id
  );

  if (!record) {
    return res.status(404).json({ error: 'Analysis record not found.' });
  }

  return res.json({ analysis: record });
});

app.patch('/api/analyses/:id', requireAuth, (req, res) => {
  const { status, notes, rescan } = req.body || {};

  const db = readDatabase();
  const index = db.url_analyses.findIndex(
    (item) => item.id === req.params.id && item.userId === req.user.id
  );

  if (index === -1) {
    return res.status(404).json({ error: 'Analysis record not found.' });
  }

  const existing = db.url_analyses[index];
  const updated = { ...existing };

  if (status !== undefined) {
    if (!VALID_STATUSES.includes(status)) {
      return res.status(400).json({
        error: `Invalid status. Allowed values: ${VALID_STATUSES.join(', ')}.`
      });
    }
    updated.status = status;
  }

  if (notes !== undefined) {
    if (typeof notes !== 'string') {
      return res.status(400).json({ error: 'Notes must be a text string.' });
    }
    updated.notes = notes.trim().slice(0, 500);
  }

  if (rescan === true) {
    try {
      const fresh = analyzeUrl(existing.url);
      Object.assign(updated, fresh);
      updated.analyzedAt = new Date().toISOString();
    } catch (err) {
      return res.status(400).json({ error: err.message });
    }
  }

  updated.updatedAt = new Date().toISOString();
  db.url_analyses[index] = updated;
  writeDatabase(db);

  return res.json({ analysis: updated });
});

app.delete('/api/analyses/:id', requireAuth, (req, res) => {
  const db = readDatabase();
  const index = db.url_analyses.findIndex(
    (item) => item.id === req.params.id && item.userId === req.user.id
  );

  if (index === -1) {
    return res.status(404).json({ error: 'Analysis record not found.' });
  }

  db.url_analyses.splice(index, 1);
  writeDatabase(db);

  return res.json({ message: 'Analysis record deleted.', id: req.params.id });
});

app.delete('/api/analyses', requireAuth, (req, res) => {
  const db = readDatabase();
  const before = db.url_analyses.length;
  db.url_analyses = db.url_analyses.filter((item) => item.userId !== req.user.id);
  const deletedCount = before - db.url_analyses.length;
  writeDatabase(db);

  return res.json({ message: 'Scan history cleared.', deletedCount });
});

// Handle unknown /api routes cleanly
app.use('/api', (req, res) => {
  res.status(404).json({ error: 'API endpoint not found.' });
});

// ============================================================================
// Static Frontend Serving
// ============================================================================

app.use(express.static(path.join(__dirname, 'public')));

app.get('*', (req, res) => {
  res.sendFile(path.join(__dirname, 'public', 'index.html'));
});

// Global error handler
app.use((err, req, res, next) => {
  console.error('Unhandled server error:', err);
  res.status(500).json({ error: 'Internal server error.' });
});

app.listen(PORT, () => {
  console.log(`PhishGuard server running on http://localhost:${PORT}`);
});
