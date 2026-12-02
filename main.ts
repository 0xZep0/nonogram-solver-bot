import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const TOTAL_WORK = 34000000;
const DEBUG = false;
function log(...args) {
if (DEBUG) console.error(...args);
}
function mulberry32(seed) {
let a = seed >>> 0;
return function () {
a = (a + 0x6d2b79f5) >>> 0;
let t = a;
t = Math.imul(t ^ (t >>> 15), t | 1);
t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
}
const MAXL = 128;
const ZOB = [];
{
const rnd = mulberry32(0x9e3779b9);
for (let p = 0; p < MAXL; p++) {
const row = new Int32Array(3);
for (let v = 0; v < 3; v++) row[v] = (rnd() * 4294967296) | 0;
ZOB.push(row);
}
}
function readPuzzle(text) {
const lines = text.trim().split('\n');
const [width, height] = lines[0].split(' ').map(Number);
const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
const rows = lines.slice(1, 1 + height).map(clue);
const cols = lines.slice(1 + height, 1 + height + width).map(clue);
return { width, height, rows, cols };
}
function puzzleSeed(puzzle) {
let h = 2166136261 >>> 0;
const mix = (n) => {
h ^= n + 0x9e3779b9;
h = Math.imul(h, 16777619);
};
mix(puzzle.width);
mix(puzzle.height);
for (const c of puzzle.rows) {
mix(c.length + 7);
for (const v of c) mix(v);
}
for (const c of puzzle.cols) {
mix(c.length + 13);
for (const v of c) mix(v);
}
return h >>> 0;
}
class LineDP {
constructor(maxL, maxK) {
this.f = new Float64Array((maxK + 1) * (maxL + 2));
this.b = new Float64Array((maxK + 1) * (maxL + 2));
this.diff = new Float64Array(maxL + 1);
this.emptyBefore = new Int32Array(maxL + 1);
this.filledBefore = new Int32Array(maxL + 1);
this.fillSup = new Float64Array(maxL);
this.emptySup = new Float64Array(maxL);
}
solve(line, L, clue, out) {
const k = clue.length;
const W1 = L + 2;
const f = this.f;
const b = this.b;
const eb = this.emptyBefore;
const fb = this.filledBefore;
eb[0] = 0;
fb[0] = 0;
for (let i = 0; i < L; i++) {
eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
}
for (let i = 0; i <= L; i++) f[i] = fb[i] === 0 ? 1 : 0;
for (let j = 1; j <= k; j++) {
const len = clue[j - 1];
const base = j * W1;
const prev = (j - 1) * W1;
f[base] = 0;
for (let i = 1; i <= L; i++) {
let ways = line[i - 1] !== FILLED ? f[base + i - 1] : 0;
const s = i - len;
if (s >= 0 && eb[i] - eb[s] === 0) {
if (j === 1) ways += f[s];
else if (s >= 1 && line[s - 1] !== FILLED) ways += f[prev + s - 1];
}
f[base + i] = ways;
}
}
const total = f[k * W1 + L];
if (total === 0) return 0;
const kb = k * W1;
for (let i = 0; i <= L; i++) b[kb + i] = fb[L] - fb[i] === 0 ? 1 : 0;
for (let j = k - 1; j >= 0; j--) {
const len = clue[j];
const base = j * W1;
const next = (j + 1) * W1;
b[base + L] = 0;
for (let i = L - 1; i >= 0; i--) {
let ways = line[i] !== FILLED ? b[base + i + 1] : 0;
const e = i + len;
if (e <= L && eb[e] - eb[i] === 0) {
if (j === k - 1) ways += b[kb + e];
else if (e < L && line[e] !== FILLED) ways += b[next + e + 1];
}
b[base + i] = ways;
}
}
const fillSup = this.fillSup;
const emptySup = this.emptySup;
const diff = this.diff;
for (let i = 0; i <= L; i++) diff[i] = 0;
for (let j = 0; j < k; j++) {
const len = clue[j];
const base = j * W1;
const next = (j + 1) * W1;
for (let s = 0; s + len <= L; s++) {
const e = s + len;
if (eb[e] - eb[s] !== 0) continue;
let left;
if (j === 0) left = f[s];
else {
if (s < 1 || line[s - 1] === FILLED) continue;
left = f[base + s - 1];
}
if (left === 0) continue;
let right;
if (j === k - 1) right = b[kb + e];
else {
if (e >= L || line[e] === FILLED) continue;
right = b[next + e + 1];
}
if (right === 0) continue;
const ways = left * right;
diff[s] += ways;
diff[e] -= ways;
}
}
let run = 0;
for (let c = 0; c < L; c++) {
run += diff[c];
fillSup[c] = run;
if (line[c] === FILLED) {
emptySup[c] = 0;
} else {
let es = 0;
for (let j = 0; j <= k; j++) es += f[j * W1 + c] * b[j * W1 + c + 1];
emptySup[c] = es;
}
out[c] = run === 0 ? EMPTY : emptySup[c] === 0 ? FILLED : UNKNOWN;
}
return total;
}
weightedMsg(line, L, clue, prior, msgOut) {
const k = clue.length;
const W1 = L + 2;
const f = this.f;
const b = this.b;
const eb = this.emptyBefore;
const wF = this._wF ?? (this._wF = new Float64Array(MAXL));
const wE = this._wE ?? (this._wE = new Float64Array(MAXL));
const prefLogF = this._prefLogF ?? (this._prefLogF = new Float64Array(MAXL + 1));
eb[0] = 0;
prefLogF[0] = 0;
for (let i = 0; i < L; i++) {
eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
if (line[i] === FILLED) {
wF[i] = 1;
wE[i] = 0;
prefLogF[i + 1] = prefLogF[i];
} else if (line[i] === EMPTY) {
wF[i] = 0;
wE[i] = 1;
prefLogF[i + 1] = prefLogF[i] - 1e9;
} else {
const p = prior[i];
const s = p >= 0 ? 1 / (1 + Math.exp(-p)) : Math.exp(p) / (1 + Math.exp(p));
wF[i] = s;
wE[i] = 1 - s;
prefLogF[i + 1] = prefLogF[i] + Math.log(s);
}
}
f[0] = 1;
for (let i = 1; i <= L; i++) f[i] = f[i - 1] * wE[i - 1];
for (let j = 1; j <= k; j++) {
const len = clue[j - 1];
const base = j * W1;
const prev = (j - 1) * W1;
f[base] = 0;
for (let i = 1; i <= L; i++) {
let ways = f[base + i - 1] * wE[i - 1];
const s = i - len;
if (s >= 0 && eb[i] - eb[s] === 0) {
const blockW = Math.exp(prefLogF[i] - prefLogF[s]);
if (j === 1) ways += f[s] * blockW;
else if (s >= 1) ways += f[prev + s - 1] * wE[s - 1] * blockW;
}
f[base + i] = ways;
}
}
const kb = k * W1;
b[kb + L] = 1;
for (let i = L - 1; i >= 0; i--) b[kb + i] = b[kb + i + 1] * wE[i];
for (let j = k - 1; j >= 0; j--) {
const len = clue[j];
const base = j * W1;
const next = (j + 1) * W1;
b[base + L] = 0;
for (let i = L - 1; i >= 0; i--) {
let ways = b[base + i + 1] * wE[i];
const e = i + len;
if (e <= L && eb[e] - eb[i] === 0) {
const blockW = Math.exp(prefLogF[e] - prefLogF[i]);
if (j === k - 1) ways += b[kb + e] * blockW;
else if (e < L) ways += b[next + e + 1] * wE[e] * blockW;
}
b[base + i] = ways;
}
}
const fillSup = this.fillSup;
const diff = this.diff;
for (let i = 0; i <= L; i++) diff[i] = 0;
for (let j = 0; j < k; j++) {
const len = clue[j];
const base = j * W1;
const next = (j + 1) * W1;
for (let s = 0; s + len <= L; s++) {
const e = s + len;
if (eb[e] - eb[s] !== 0) continue;
let left;
if (j === 0) left = f[s];
else {
if (s < 1) continue;
left = f[base + s - 1] * wE[s - 1];
}
if (left === 0) continue;
let right;
if (j === k - 1) right = b[kb + e];
else {
if (e >= L) continue;
right = b[next + e + 1] * wE[e];
}
if (right === 0) continue;
const ways = left * Math.exp(prefLogF[e] - prefLogF[s]) * right;
diff[s] += ways;
diff[e] -= ways;
}
}
let run = 0;
for (let c = 0; c < L; c++) {
run += diff[c];
const fs = run > 0 ? run : 0;
fillSup[c] = fs;
if (line[c] === FILLED) {
msgOut[c] = 15;
continue;
}
if (line[c] === EMPTY) {
msgOut[c] = -15;
continue;
}
let es = 0;
for (let j = 0; j <= k; j++) es += f[j * W1 + c] * wE[c] * b[j * W1 + c + 1];
if (fs === 0 && es === 0) msgOut[c] = 0;
else if (fs === 0) msgOut[c] = -15;
else if (es === 0) msgOut[c] = 15;
else {
const v = Math.log((fs * wE[c]) / (es * wF[c]));
msgOut[c] = !Number.isFinite(v) ? 0 : v > 15 ? 15 : v < -15 ? -15 : v;
}
}
}
costTables(cells, L, clue, costF, costE) {
const k = clue.length;
const W1 = L + 2;
const f = this.f;
const b = this.b;
const prefFlipF = this._prefFlipF ?? (this._prefFlipF = new Float64Array(MAXL + 1));
prefFlipF[0] = 0;
for (let i = 0; i < L; i++) prefFlipF[i + 1] = prefFlipF[i] + (cells[i] === FILLED ? 0 : 1);
const flipE = (i) => (cells[i] === EMPTY ? 0 : 1);
for (let i = 0; i <= L; i++) f[i] = i - prefFlipF[i];
for (let j = 1; j <= k; j++) {
const len = clue[j - 1];
const base = j * W1;
const prev = (j - 1) * W1;
f[base] = 1e18;
for (let i = 1; i <= L; i++) {
let best = f[base + i - 1] + flipE(i - 1);
const s = i - len;
if (s >= 0) {
const blockCost = prefFlipF[i] - prefFlipF[s];
const v = j === 1 ? f[s] + blockCost : s >= 1 ? f[prev + s - 1] + flipE(s - 1) + blockCost : 1e18;
if (v < best) best = v;
}
f[base + i] = best;
}
}
const dist = f[k * W1 + L];
const kb = k * W1;
for (let i = 0; i <= L; i++) b[kb + i] = L - i - (prefFlipF[L] - prefFlipF[i]);
for (let j = k - 1; j >= 0; j--) {
const len = clue[j];
const base = j * W1;
const next = (j + 1) * W1;
b[base + L] = 1e18;
for (let i = L - 1; i >= 0; i--) {
let best = b[base + i + 1] + flipE(i);
const e = i + len;
if (e <= L) {
const blockCost = prefFlipF[e] - prefFlipF[i];
const v = j === k - 1 ? b[kb + e] + blockCost : e < L ? b[next + e + 1] + flipE(e) + blockCost : 1e18;
if (v < best) best = v;
}
b[base + i] = best;
}
}
for (let c = 0; c < L; c++) {
costF[c] = 1e18;
let ce = 1e18;
for (let j = 0; j <= k; j++) {
const v = f[j * W1 + c] + flipE(c) + b[j * W1 + c + 1];
if (v < ce) ce = v;
}
costE[c] = ce;
}
for (let j = 0; j < k; j++) {
const len = clue[j];
const base = j * W1;
const next = (j + 1) * W1;
for (let s = 0; s + len <= L; s++) {
const e = s + len;
let left;
if (j === 0) left = f[s];
else {
if (s < 1) continue;
left = f[base + s - 1] + flipE(s - 1);
}
let right;
if (j === k - 1) right = b[kb + e];
else {
if (e >= L) continue;
right = b[next + e + 1] + flipE(e);
}
const v = left + (prefFlipF[e] - prefFlipF[s]) + right;
for (let c = s; c < e; c++) if (v < costF[c]) costF[c] = v;
}
}
return dist;
}
mapArrangement(clue, L, costF, costE, arr) {
const k = clue.length;
const W1 = L + 2;
const f = this.f;
const prefF = this._prefCostF ?? (this._prefCostF = new Float64Array(MAXL + 1));
const prefE = this._prefCostE ?? (this._prefCostE = new Float64Array(MAXL + 1));
const choice = this._choice ?? (this._choice = new Int32Array((64 + 1) * (MAXL + 2)));
prefF[0] = 0;
prefE[0] = 0;
for (let i = 0; i < L; i++) {
prefF[i + 1] = prefF[i] + costF[i];
prefE[i + 1] = prefE[i] + costE[i];
}
for (let i = 0; i <= L; i++) f[i] = prefE[i];
for (let j = 1; j <= k; j++) {
const len = clue[j - 1];
const base = j * W1;
const prev = (j - 1) * W1;
f[base] = 1e18;
for (let i = 1; i <= L; i++) {
let best = f[base + i - 1] + costE[i - 1];
let ch = -1;
const s = i - len;
if (s >= 0) {
const blockCost = prefF[i] - prefF[s];
const v = j === 1 ? f[s] + blockCost : s >= 1 ? f[prev + s - 1] + costE[s - 1] + blockCost : 1e18;
if (v < best) {
best = v;
ch = s;
}
}
f[base + i] = best;
choice[base + i] = ch;
}
}
for (let i = 0; i < L; i++) arr[i] = EMPTY;
let i = L;
let j = k;
while (j > 0) {
const ch = choice[j * W1 + i];
if (ch === -1) {
i--;
} else {
for (let t = ch; t < ch + clue[j - 1]; t++) arr[t] = FILLED;
i = ch - 1;
j--;
}
}
return f[k * W1 + L];
}
}
class Solver {
constructor(puzzle) {
this.W = puzzle.width;
this.H = puzzle.height;
this.rows = puzzle.rows;
this.cols = puzzle.cols;
this.N = this.W * this.H;
this.seed = puzzleSeed(puzzle);
const maxK = Math.max(...this.rows.map((c) => c.length), ...this.cols.map((c) => c.length), 1);
this.dp = new LineDP(Math.max(this.W, this.H), maxK);
this.cache = new Map();
this.work = 0;
this.budget = Infinity;
this.lineBuf = new Int8Array(Math.max(this.W, this.H));
this.lineOut = new Int8Array(Math.max(this.W, this.H));
this.propF = new Int32Array(this.N);
this.propE = new Int32Array(this.N);
this.bestGrid = null;
this.bestUnknown = Infinity;
this.resumeGrid = null;
this.resumeUnknown = Infinity;
this.locked = null;
this._queue = [];
this._inq = new Uint8Array(this.H + this.W);
this._curLine = 0;
this._prior = new Float64Array(Math.max(this.W, this.H));
this._msg = new Float64Array(Math.max(this.W, this.H));
this.statHit = 0;
this.statMiss = 0;
this.statNodes = 0;
this.probedStamp = new Int32Array(this.N);
this.rnd = mulberry32(this.seed);
}
lineWork(L, k, mult) {
return Math.floor((4 + ((L * (k + 2)) >> 4)) * mult);
}
newState() {
const st = {
grid: new Int8Array(this.N),
rowHash: new Int32Array(this.H),
colHash: new Int32Array(this.W),
lineTotal: new Float64Array(this.H + this.W).fill(Infinity),
dirty: new Uint8Array(this.H + this.W).fill(1),
rowVer: new Int32Array(this.H),
colVer: new Int32Array(this.W),
seenRowVer: new Int32Array(this.N).fill(-1),
seenColVer: new Int32Array(this.N).fill(-1),
msgR: new Float64Array(this.N),
msgC: new Float64Array(this.N),
rmsgR: new Float64Array(this.N),
rmsgC: new Float64Array(this.N),
unknown: this.N,
};
for (let y = 0; y < this.H; y++) {
let h = 0;
for (let x = 0; x < this.W; x++) h ^= ZOB[x][0];
st.rowHash[y] = h;
}
for (let x = 0; x < this.W; x++) {
let h = 0;
for (let y = 0; y < this.H; y++) h ^= ZOB[y][0];
st.colHash[x] = h;
}
return st;
}
cloneState(st, shareAux = false) {
this.work += this.N >> 5;
return {
grid: st.grid.slice(),
rowHash: st.rowHash.slice(),
colHash: st.colHash.slice(),
lineTotal: st.lineTotal.slice(),
dirty: st.dirty.slice(),
rowVer: st.rowVer.slice(),
colVer: st.colVer.slice(),
seenRowVer: shareAux ? st.seenRowVer : st.seenRowVer.slice(),
seenColVer: shareAux ? st.seenColVer : st.seenColVer.slice(),
msgR: shareAux ? st.msgR : st.msgR.slice(),
msgC: shareAux ? st.msgC : st.msgC.slice(),
rmsgR: shareAux ? st.rmsgR : st.rmsgR.slice(),
rmsgC: shareAux ? st.rmsgC : st.rmsgC.slice(),
unknown: st.unknown,
};
}
setCell(st, idx, val) {
const old = st.grid[idx];
if (old === val) return false;
const y = (idx / this.W) | 0;
const x = idx % this.W;
st.grid[idx] = val;
st.rowHash[y] ^= ZOB[x][old] ^ ZOB[x][val];
st.colHash[x] ^= ZOB[y][old] ^ ZOB[y][val];
st.rowVer[y]++;
st.colVer[x]++;
st.dirty[y] = 1;
st.dirty[this.H + x] = 1;
if (old === UNKNOWN && val !== UNKNOWN) st.unknown--;
else if (old !== UNKNOWN && val === UNKNOWN) st.unknown++;
return true;
}
setCellQ(st, idx, val, queue, inq) {
const old = st.grid[idx];
if (old === val) return;
const y = (idx / this.W) | 0;
const x = idx % this.W;
st.grid[idx] = val;
st.rowHash[y] ^= ZOB[x][old] ^ ZOB[x][val];
st.colHash[x] ^= ZOB[y][old] ^ ZOB[y][val];
st.rowVer[y]++;
st.colVer[x]++;
if (old === UNKNOWN) st.unknown--;
const perp = this._curLine < this.H ? this.H + x : y;
if (!inq[perp]) {
inq[perp] = 1;
queue.push(perp);
}
}
readLine(st, lineId, buf) {
if (lineId < this.H) {
const base = lineId * this.W;
for (let x = 0; x < this.W; x++) buf[x] = st.grid[base + x];
return this.W;
}
const x = lineId - this.H;
for (let y = 0; y < this.H; y++) buf[y] = st.grid[y * this.W + x];
return this.H;
}
solveLineCached(st, lineId) {
const isRow = lineId < this.H;
const L = isRow ? this.W : this.H;
const clue = isRow ? this.rows[lineId] : this.cols[lineId - this.H];
const buf = this.lineBuf;
this.readLine(st, lineId, buf);
const hash = (isRow ? st.rowHash[lineId] : st.colHash[lineId - this.H]) >>> 0;
const key = lineId * 4294967296 + hash;
const hit = this.cache.get(key);
if (hit) {
let same = true;
for (let i = 0; i < L; i++) {
if (hit.snap[i] !== buf[i]) {
same = false;
break;
}
}
if (same) {
this.work += 1;
this.statHit++;
return hit;
}
}
this.work += this.lineWork(L, clue.length, 1);
this.statMiss++;
const out = new Int8Array(L);
const total = this.dp.solve(buf, L, clue, out);
const entry = {
snap: Int8Array.from(buf.subarray(0, L)),
out,
total,
contra: total === 0,
};
if (this.cache.size > 400000) this.cache.clear();
this.cache.set(key, entry);
return entry;
}
propagate(st) {
const queue = this._queue;
const inq = this._inq;
queue.length = 0;
inq.fill(0);
for (let l = 0; l < this.H + this.W; l++) {
if (st.dirty[l]) {
st.dirty[l] = 0;
inq[l] = 1;
queue.push(l);
}
}
let head = 0;
while (head < queue.length) {
if (this.work > this.budget) return 'budget';
const lineId = queue[head++];
inq[lineId] = 0;
this._curLine = lineId;
const isRow = lineId < this.H;
const L = isRow ? this.W : this.H;
let hasUnknown = false;
if (isRow) {
const base = lineId * this.W;
for (let x = 0; x < L; x++) if (st.grid[base + x] === UNKNOWN) { hasUnknown = true; break; }
} else {
const x = lineId - this.H;
for (let y = 0; y < L; y++) if (st.grid[y * this.W + x] === UNKNOWN) { hasUnknown = true; break; }
}
if (!hasUnknown) {
if (!this.checkFullLine(st, lineId)) {
this.contraLine = lineId;
if (this.contraLines) this.contraLines.add(lineId);
return 'contradiction';
}
st.lineTotal[lineId] = 1;
continue;
}
const res = this.solveLineCached(st, lineId);
st.lineTotal[lineId] = res.total;
if (res.contra) {
this.contraLine = lineId;
if (this.contraLines) this.contraLines.add(lineId);
return 'contradiction';
}
const out = res.out;
if (isRow) {
const base = lineId * this.W;
for (let x = 0; x < L; x++) {
if (out[x] !== UNKNOWN && st.grid[base + x] === UNKNOWN) {
this.setCellQ(st, base + x, out[x], queue, inq);
if (this.trackForced) this.forcedBy.set(base + x, lineId);
}
}
} else {
const x = lineId - this.H;
for (let y = 0; y < L; y++) {
const idx = y * this.W + x;
if (out[y] !== UNKNOWN && st.grid[idx] === UNKNOWN) {
this.setCellQ(st, idx, out[y], queue, inq);
if (this.trackForced) this.forcedBy.set(idx, lineId);
}
}
}
}
if (st.unknown === 0) return this.verify(st.grid) ? 'solved' : 'contradiction';
return 'stuck';
}
checkFullLine(st, lineId) {
const isRow = lineId < this.H;
const clue = isRow ? this.rows[lineId] : this.cols[lineId - this.H];
const L = isRow ? this.W : this.H;
let j = 0;
let run = 0;
for (let i = 0; i <= L; i++) {
const v = i < L ? (isRow ? st.grid[lineId * this.W + i] : st.grid[i * this.W + (lineId - this.H)]) : EMPTY;
if (v === FILLED) run++;
else if (run > 0) {
if (j >= clue.length || clue[j] !== run) return false;
j++;
run = 0;
}
}
return j === clue.length;
}
verify(grid) {
for (let y = 0; y < this.H; y++) if (!this.lineMatches(grid, y, true)) return false;
for (let x = 0; x < this.W; x++) if (!this.lineMatches(grid, x, false)) return false;
return true;
}
lineMatches(grid, lineId, isRow) {
const clue = isRow ? this.rows[lineId] : this.cols[lineId];
const L = isRow ? this.W : this.H;
let j = 0;
let run = 0;
for (let i = 0; i <= L; i++) {
const v = i < L ? (isRow ? grid[lineId * this.W + i] : grid[i * this.W + lineId]) : EMPTY;
if (v === FILLED) run++;
else if (run > 0) {
if (j >= clue.length || clue[j] !== run) return false;
j++;
run = 0;
}
}
return j === clue.length;
}
noteBest(st) {
if (this.inRepair) return;
if (st.unknown < this.bestUnknown) {
this.bestUnknown = st.unknown;
this.bestGrid = st.grid.slice();
}
}
bpRun(st, maxRounds, reinforce = 0, reinf = false, ramp = false) {
const prior = this._prior;
const msg = this._msg;
const buf = this.lineBuf;
const mR = reinf ? st.rmsgR : st.msgR;
const mC = reinf ? st.rmsgC : st.msgC;
for (let r = 0; r < maxRounds; r++) {
if (this.work > this.budget) return false;
const reinfNow = ramp ? (reinforce * (r + 1)) / maxRounds : reinforce;
let maxChange = 0;
for (let y = 0; y < this.H; y++) {
this.readLine(st, y, buf);
for (let x = 0; x < this.W; x++) prior[x] = mC[y * this.W + x];
this.work += this.lineWork(this.W, this.rows[y].length, 2);
this.dp.weightedMsg(buf, this.W, this.rows[y], prior, msg);
for (let x = 0; x < this.W; x++) {
const i = y * this.W + x;
if (st.grid[i] !== UNKNOWN) continue;
let nv = mR[i] * 0.5 + msg[x] * 0.5;
if (reinfNow > 0) {
const b = mR[i] + mC[i];
nv += reinfNow * Math.sign(b) * Math.min(1, Math.abs(b) / 4);
nv = nv > 15 ? 15 : nv < -15 ? -15 : nv;
}
const d = Math.abs(nv - mR[i]);
if (d > maxChange) maxChange = d;
mR[i] = nv;
}
}
for (let x = 0; x < this.W; x++) {
this.readLine(st, this.H + x, buf);
for (let y = 0; y < this.H; y++) prior[y] = mR[y * this.W + x];
this.work += this.lineWork(this.H, this.cols[x].length, 2);
this.dp.weightedMsg(buf, this.H, this.cols[x], prior, msg);
for (let y = 0; y < this.H; y++) {
const i = y * this.W + x;
if (st.grid[i] !== UNKNOWN) continue;
let nv = mC[i] * 0.5 + msg[y] * 0.5;
if (reinfNow > 0) {
const b = mR[i] + mC[i];
nv += reinfNow * Math.sign(b) * Math.min(1, Math.abs(b) / 4);
nv = nv > 15 ? 15 : nv < -15 ? -15 : nv;
}
const d = Math.abs(nv - mC[i]);
if (d > maxChange) maxChange = d;
mC[i] = nv;
}
}
if (maxChange < 0.02) break;
}
return true;
}
belief(st, i) {
return st.msgR[i] + st.msgC[i];
}
beliefR(st, i) {
return st.rmsgR[i] + st.rmsgC[i];
}
makeCandidate(st, byRows, noise, rnd, useReinf = true) {
const g = new Int8Array(this.N);
const costF = new Float64Array(Math.max(this.W, this.H));
const costE = new Float64Array(Math.max(this.W, this.H));
const arr = new Int8Array(Math.max(this.W, this.H));
const soft = (b) => Math.log1p(Math.exp(-Math.abs(b))) + (b < 0 ? -b : 0);
if (byRows) {
for (let y = 0; y < this.H; y++) {
for (let x = 0; x < this.W; x++) {
const i = y * this.W + x;
if (this.locked[i]) { costF[x] = st.grid[i] === FILLED ? 0 : 1e9; costE[x] = st.grid[i] === EMPTY ? 0 : 1e9; }
else {
const b = (useReinf ? this.beliefR(st, i) : this.belief(st, i)) + (noise ? (rnd() - 0.5) * noise : 0);
costF[x] = soft(b);
costE[x] = soft(-b);
}
}
this.work += this.lineWork(this.W, this.rows[y].length, 1);
this.dp.mapArrangement(this.rows[y], this.W, costF, costE, arr);
for (let x = 0; x < this.W; x++) g[y * this.W + x] = arr[x];
}
} else {
for (let x = 0; x < this.W; x++) {
for (let y = 0; y < this.H; y++) {
const i = y * this.W + x;
if (this.locked[i]) { costF[y] = st.grid[i] === FILLED ? 0 : 1e9; costE[y] = st.grid[i] === EMPTY ? 0 : 1e9; }
else {
const b = (useReinf ? this.beliefR(st, i) : this.belief(st, i)) + (noise ? (rnd() - 0.5) * noise : 0);
costF[y] = soft(b);
costE[y] = soft(-b);
}
}
this.work += this.lineWork(this.H, this.cols[x].length, 1);
this.dp.mapArrangement(this.cols[x], this.H, costF, costE, arr);
for (let y = 0; y < this.H; y++) g[y * this.W + x] = arr[y];
}
}
return g;
}
localSearch(st, g, rnd, maxFlips) {
const W = this.W;
const H = this.H;
const rowDist = new Float64Array(H);
const colDist = new Float64Array(W);
const rowCF = [];
const rowCE = [];
const colCF = [];
const colCE = [];
for (let y = 0; y < H; y++) { rowCF.push(new Float64Array(W)); rowCE.push(new Float64Array(W)); }
for (let x = 0; x < W; x++) { colCF.push(new Float64Array(H)); colCE.push(new Float64Array(H)); }
const buf = this.lineBuf;
const computeRow = (y) => {
for (let x = 0; x < W; x++) buf[x] = g[y * W + x];
this.work += this.lineWork(W, this.rows[y].length, 1);
rowDist[y] = this.dp.costTables(buf, W, this.rows[y], rowCF[y], rowCE[y]);
};
const computeCol = (x) => {
for (let y = 0; y < H; y++) buf[y] = g[y * W + x];
this.work += this.lineWork(H, this.cols[x].length, 1);
colDist[x] = this.dp.costTables(buf, H, this.cols[x], colCF[x], colCE[x]);
};
let cost = 0;
for (let y = 0; y < H; y++) { computeRow(y); cost += rowDist[y]; }
for (let x = 0; x < W; x++) { computeCol(x); cost += colDist[x]; }
let bestCost = cost;
let best = g.slice();
const tabu = new Int32Array(this.N).fill(-1000000000);
let flips = 0;
let sinceImprove = 0;
let perturbations = 0;
const deltaOf = (idx) => {
const y = (idx / W) | 0;
const x = idx % W;
const cur = g[idx];
const ndRow = Math.min((cur === FILLED ? rowCE[y][x] : rowCF[y][x]) - 1, (cur === FILLED ? rowCF[y][x] : rowCE[y][x]) + 1);
const ndCol = Math.min((cur === FILLED ? colCE[x][y] : colCF[x][y]) - 1, (cur === FILLED ? colCF[x][y] : colCE[x][y]) + 1);
return ndRow - rowDist[y] + (ndCol - colDist[x]);
};
const recomputeCost = () => {
cost = 0;
for (let y = 0; y < H; y++) cost += rowDist[y];
for (let x = 0; x < W; x++) cost += colDist[x];
};
const repairLine = (line) => {
const isRow = line < H;
const L = isRow ? W : H;
const clue = isRow ? this.rows[line] : this.cols[line - H];
const costF = new Float64Array(L);
const costE = new Float64Array(L);
const arr = new Int8Array(L);
for (let i = 0; i < L; i++) {
const idx = isRow ? line * W + i : i * W + (line - H);
if (this.locked[idx]) {
costF[i] = g[idx] === FILLED ? 0 : 1e9;
costE[i] = g[idx] === EMPTY ? 0 : 1e9;
continue;
}
const y = (idx / W) | 0;
const x = idx % W;
const perpDist = isRow ? colDist[x] : rowDist[y];
const perpCF = isRow ? colCF[x][y] : rowCF[y][x];
const perpCE = isRow ? colCE[x][y] : rowCE[y][x];
const cur = g[idx];
costF[i] = cur === FILLED ? 0 : Math.min(perpCF - 1, perpCE + 1) - perpDist;
costE[i] = cur === EMPTY ? 0 : Math.min(perpCE - 1, perpCF + 1) - perpDist;
}
this.work += this.lineWork(L, clue.length, 1);
this.dp.mapArrangement(clue, L, costF, costE, arr);
let changed = 0;
for (let i = 0; i < L; i++) {
const idx = isRow ? line * W + i : i * W + (line - H);
if (g[idx] !== arr[i]) {
g[idx] = arr[i];
tabu[idx] = flips;
changed++;
const y = (idx / W) | 0;
const x = idx % W;
if (isRow) computeCol(x);
else computeRow(y);
}
}
if (isRow) computeRow(line);
else computeCol(line - H);
flips += Math.max(changed, 1);
recomputeCost();
return changed;
};
const sweepRepair = () => {
let improved = false;
for (let sweep = 0; sweep < 12 && cost > 0; sweep++) {
if (this.work > this.budget) break;
const before = cost;
for (let y = 0; y < H; y++) if (rowDist[y] > 0) repairLine(y);
for (let x = 0; x < W; x++) if (colDist[x] > 0) repairLine(H + x);
if (cost < before) improved = true;
else break;
}
return improved;
};
while (cost > 0 && flips < maxFlips) {
if (this.work > this.budget) break;
if (sinceImprove > 250) {
const beforeBest = bestCost;
sweepRepair();
if (cost < bestCost) {
bestCost = cost;
best = g.slice();
sinceImprove = 0;
continue;
}
if (bestCost < beforeBest) {
sinceImprove = 0;
continue;
}
if (perturbations >= 160) break;
perturbations++;
g.set(best);
for (let y = 0; y < H; y++) computeRow(y);
for (let x = 0; x < W; x++) computeCol(x);
recomputeCost();
const badCells = [];
for (let y = 0; y < H; y++) if (rowDist[y] > 0) for (let x = 0; x < W; x++) if (!this.locked[y * W + x]) badCells.push(y * W + x);
for (let x = 0; x < W; x++) if (colDist[x] > 0) for (let y = 0; y < H; y++) if (!this.locked[y * W + x]) badCells.push(y * W + x);
const m = 3 + ((rnd() * 8) | 0) + (bestCost > 30 ? 6 : 0);
for (let t = 0; t < m && badCells.length > 0; t++) {
const idx = badCells[(rnd() * badCells.length) | 0];
g[idx] = g[idx] === FILLED ? EMPTY : FILLED;
tabu[idx] = flips;
computeRow((idx / W) | 0);
computeCol(idx % W);
flips++;
}
recomputeCost();
sinceImprove = 0;
continue;
}
const bad = [];
for (let y = 0; y < H; y++) if (rowDist[y] > 0) bad.push(y);
for (let x = 0; x < W; x++) if (colDist[x] > 0) bad.push(H + x);
if (bad.length === 0) break;
const line = bad[(rnd() * bad.length) | 0];
const isRow = line < H;
const L = isRow ? W : H;
let bestDelta = Infinity;
let bestCells = [];
for (let i = 0; i < L; i++) {
const idx = isRow ? line * W + i : i * W + (line - H);
if (this.locked[idx]) continue;
const d = deltaOf(idx);
const isTabu = flips - tabu[idx] < 9 && cost + d >= bestCost;
if (isTabu) continue;
if (d < bestDelta) {
bestDelta = d;
bestCells = [idx];
} else if (d === bestDelta) bestCells.push(idx);
}
if ((bestDelta >= 0 || bestCells.length === 0) && rnd() < 0.5) {
repairLine(line);
if (cost < bestCost) {
bestCost = cost;
best = g.slice();
sinceImprove = 0;
} else sinceImprove += 8;
continue;
}
if (bestCells.length === 0) {
tabu.fill(-1000000000);
continue;
}
let idx;
const temp = 0.05 + 0.8 * Math.pow(0.99995, flips);
if (bestDelta > 0 && rnd() >= Math.exp(-bestDelta / temp)) {
const flippable = [];
for (let i = 0; i < L; i++) {
const c = isRow ? line * W + i : i * W + (line - H);
if (!this.locked[c]) flippable.push(c);
}
idx = flippable[(rnd() * flippable.length) | 0];
} else if (bestDelta >= 0 && rnd() < 0.6) {
const sideways = [];
for (let i = 0; i < L; i++) {
const c = isRow ? line * W + i : i * W + (line - H);
if (this.locked[c]) continue;
if (deltaOf(c) <= bestDelta + 1) sideways.push(c);
}
idx = sideways.length > 0 ? sideways[(rnd() * sideways.length) | 0] : bestCells[(rnd() * bestCells.length) | 0];
} else if (rnd() < 0.1) {
const flippable = [];
for (let i = 0; i < L; i++) {
const c = isRow ? line * W + i : i * W + (line - H);
if (!this.locked[c]) flippable.push(c);
}
idx = flippable[(rnd() * flippable.length) | 0];
} else {
idx = bestCells[(rnd() * bestCells.length) | 0];
}
const y = (idx / W) | 0;
const x = idx % W;
g[idx] = g[idx] === FILLED ? EMPTY : FILLED;
tabu[idx] = flips;
computeRow(y);
computeCol(x);
recomputeCost();
flips++;
if (cost < bestCost) {
bestCost = cost;
best = g.slice();
sinceImprove = 0;
} else {
sinceImprove++;
}
}
return { solved: bestCost === 0, grid: best, cost: bestCost, flips };
}
stateFromGrid(grid, unknownMask, msgR, msgC) {
const st = this.newState();
for (let i = 0; i < this.N; i++) {
if (!unknownMask[i]) this.setCell(st, i, grid[i]);
}
if (msgR) st.msgR.set(msgR);
if (msgC) st.msgC.set(msgC);
return st;
}
exactRepair(st, bestGrid) {
const buf = this.lineBuf;
const cf = new Float64Array(Math.max(this.W, this.H));
const ce = new Float64Array(Math.max(this.W, this.H));
const violated = [];
for (let y = 0; y < this.H; y++) {
for (let x = 0; x < this.W; x++) buf[x] = bestGrid[y * this.W + x];
this.work += this.lineWork(this.W, this.rows[y].length, 1);
if (this.dp.costTables(buf, this.W, this.rows[y], cf, ce) > 0) violated.push(y);
}
for (let x = 0; x < this.W; x++) {
for (let y = 0; y < this.H; y++) buf[y] = bestGrid[y * this.W + x];
this.work += this.lineWork(this.H, this.cols[x].length, 1);
if (this.dp.costTables(buf, this.H, this.cols[x], cf, ce) > 0) violated.push(this.H + x);
}
if (violated.length === 0) return this.verify(bestGrid) ? bestGrid : null;
const inSet = new Uint8Array(this.N);
for (const line of violated) {
const isRow = line < this.H;
const L = isRow ? this.W : this.H;
for (let i = 0; i < L; i++) {
const idx = isRow ? line * this.W + i : i * this.W + (line - this.H);
if (!this.locked[idx]) inSet[idx] = 1;
}
}
const byMargin = [];
for (let i = 0; i < this.N; i++) {
if (this.locked[i]) continue;
const b = this.beliefR(st, i);
byMargin.push({ i, margin: bestGrid[i] === FILLED ? b : -b });
}
byMargin.sort((a, b) => a.margin - b.margin || a.i - b.i);
let marginPtr = 0;
const addLine = (line) => {
const isRow = line < this.H;
const L = isRow ? this.W : this.H;
let added = 0;
for (let i = 0; i < L; i++) {
const idx = isRow ? line * this.W + i : i * this.W + (line - this.H);
if (!this.locked[idx] && !inSet[idx]) {
inSet[idx] = 1;
added++;
}
}
return added;
};
for (let iter = 0; iter < 20; iter++) {
if (this.work > this.budget || this.repairSpent > 12000000) return null;
let count = 0;
for (let i = 0; i < this.N; i++) count += inSet[i];
if (count > 3600) return null;
const sub = this.stateFromGrid(bestGrid, inSet, st.msgR, st.msgC);
sub.rmsgR.set(st.rmsgR);
sub.rmsgC.set(st.rmsgC);
const w0 = this.work;
this.trackForced = true;
this.forcedBy = new Map();
const s0 = this.propagate(sub);
this.trackForced = false;
if (DEBUG) log('  exactRepair iter', iter, 's0', s0, 'work', this.work, 'budget', this.budget, 'repairSpent', this.repairSpent);
if (s0 === 'solved') return this.verify(sub.grid) ? sub.grid : null;
if (s0 === 'budget') return null;
if (s0 === 'contradiction') {
this.repairSpent += this.work - w0;
if (DEBUG) log('  exactRepair iter', iter, 'cells', count, 'contraLine', this.contraLine);
let addedContra = addLine(this.contraLine);
{
const cl = this.contraLine;
const isRow = cl < this.H;
const L = isRow ? this.W : this.H;
const forcerCount = new Map();
for (let i = 0; i < L; i++) {
const idx = isRow ? cl * this.W + i : i * this.W + (cl - this.H);
const fl = this.forcedBy.get(idx);
if (fl !== undefined && fl !== cl && sub.grid[idx] !== bestGrid[idx]) {
forcerCount.set(fl, (forcerCount.get(fl) || 0) + 1);
}
}
const forcerLines = [...forcerCount.entries()].sort((a, b) => b[1] - a[1] || a[0] - b[0]);
for (const [fl] of forcerLines) {
if (addedContra >= 400) break;
addedContra += addLine(fl);
}
let linesAdded = 0;
for (let i = 0; i < L && linesAdded < 8; i++) {
const idx = isRow ? cl * this.W + i : i * this.W + (cl - this.H);
if (this.locked[idx]) continue;
const b = this.beliefR(st, idx);
const margin = bestGrid[idx] === FILLED ? b : -b;
if (margin < 3) {
addedContra += addLine(isRow ? this.H + i : i);
linesAdded++;
}
}
}
if (DEBUG) log('  exactRepair contra added', addedContra, 'marginPtr', marginPtr, 'byMargin', byMargin.length);
if (addedContra === 0) {
let added = 0;
while (marginPtr < byMargin.length && added < 200) {
const c = byMargin[marginPtr++].i;
if (!inSet[c]) {
inSet[c] = 1;
added++;
}
}
if (DEBUG) log('  exactRepair margin added', added);
if (added === 0) return null;
}
continue;
}
const savedBudget = this.budget;
this.budget = Math.min(savedBudget, this.work + 4000000);
const n0 = this.statNodes;
this.inRepair = true;
this.contraLines = new Set();
let r = null;
if (sub.unknown <= 600) {
r = this.search(sub);
if (!r && this.work >= this.budget) {
this.budget = Math.min(savedBudget, this.work + 4000000);
r = this.searchLite(sub);
}
} else {
r = this.searchLite(sub);
if (!r && this.work >= this.budget) {
this.budget = Math.min(savedBudget, this.work + 4000000);
r = this.search(sub);
}
}
this.inRepair = false;
this.repairSpent += this.work - w0;
this.budget = savedBudget;
if (DEBUG) log('  exactRepair iter', iter, 'cells', count, 'subUnknown', sub.unknown, 'workUsed', this.work - w0, 'nodes', this.statNodes - n0, 'ok', !!r);
if (r && this.verify(r)) return r;
if (this.work > savedBudget) return null;
let added = 0;
for (const line of this.contraLines) added += addLine(line);
this.contraLines = null;
while (marginPtr < byMargin.length && added < 250) {
const c = byMargin[marginPtr++].i;
if (!inSet[c]) {
inSet[c] = 1;
added++;
}
}
if (added === 0) return null;
}
return null;
}
bpLocalPhase(st, phaseBudget) {
const startWork = this.work;
this.repairSpent = 0;
this.bpRun(st, 40);
st.rmsgR.set(st.msgR);
st.rmsgC.set(st.msgC);
this.bpRun(st, 80, 0.6, true, true);
if (this.work - startWork > phaseBudget) return null;
let restart = 0;
let bestCost = Infinity;
const reinfCycle = [0.3, 0.5, 0.2, 0.65, 0.4];
while (this.work - startWork < phaseBudget && this.work <= this.budget) {
const rnd = mulberry32((this.seed ^ (restart * 0x85ebca6b)) >>> 0);
const byRows = restart % 2 === 0;
const noise = restart === 0 ? 0 : 1.2 + restart * 0.6;
if (restart > 0 && restart % 2 === 1) {
if (restart % 5 === 4) {
for (let i = 0; i < this.N; i++) {
st.rmsgR[i] = (rnd() - 0.5) * 4;
st.rmsgC[i] = (rnd() - 0.5) * 4;
}
} else {
st.rmsgR.set(st.msgR);
st.rmsgC.set(st.msgC);
}
this.bpRun(st, 60, reinfCycle[restart % reinfCycle.length], true, true);
}
const cand = this.makeCandidate(st, byRows, noise, rnd, restart % 4 !== 3);
if (DEBUG) {
let c0 = 0;
const cf = new Float64Array(Math.max(this.W, this.H));
const ce = new Float64Array(Math.max(this.W, this.H));
for (let y = 0; y < this.H; y++) { this.readLine({ grid: cand }, y, this.lineBuf); c0 += this.dp.costTables(this.lineBuf, this.W, this.rows[y], cf, ce); }
for (let x = 0; x < this.W; x++) { this.readLine({ grid: cand }, this.H + x, this.lineBuf); c0 += this.dp.costTables(this.lineBuf, this.H, this.cols[x], cf, ce); }
let sharp = 0;
for (let i = 0; i < this.N; i++) if (st.grid[i] === UNKNOWN && Math.abs(this.belief(st, i)) > 6) sharp++;
log('  cand initCost', c0, 'sharp', sharp, '/', st.unknown);
}
const r = this.localSearch(st, cand, rnd, 30000);
log('  LS restart', restart, 'cost', r.cost, 'flips', r.flips, 'work', this.work);
if (r.solved && this.verify(r.grid)) return r.grid;
if (r.cost < bestCost) {
bestCost = r.cost;
this.phaseGrid = r.grid.slice();
this.phaseCost = r.cost;
this.phaseViolated = new Set();
const buf = this.lineBuf;
const cf = new Float64Array(Math.max(this.W, this.H));
const ce = new Float64Array(Math.max(this.W, this.H));
for (let y = 0; y < this.H; y++) {
for (let x = 0; x < this.W; x++) buf[x] = r.grid[y * this.W + x];
if (this.dp.costTables(buf, this.W, this.rows[y], cf, ce) > 0) this.phaseViolated.add(y);
}
for (let x = 0; x < this.W; x++) {
for (let y = 0; y < this.H; y++) buf[y] = r.grid[y * this.W + x];
if (this.dp.costTables(buf, this.H, this.cols[x], cf, ce) > 0) this.phaseViolated.add(this.H + x);
}
}
if (r.cost <= 64) {
const g = this.exactRepair(st, r.grid);
if (g) return g;
}
restart++;
if (restart % 4 === 0) this.bpRun(st, 12);
}
return null;
}
trial(st, cell, val) {
this.work += this.N >> 4;
const t = this.cloneState(st, true);
this.setCell(t, cell, val);
const status = this.propagate(t);
let changed = 0;
for (let i = 0; i < this.N; i++) if (t.grid[i] !== st.grid[i]) changed++;
return { st: t, status, changed };
}
adopt(st, t) {
for (let i = 0; i < this.N; i++) {
if (t.grid[i] !== st.grid[i]) this.setCell(st, i, t.grid[i]);
}
for (let l = 0; l < this.H + this.W; l++) st.lineTotal[l] = t.lineTotal[l];
}
probe(st, capWork) {
const startWork = this.work;
let status = this.propagate(st);
if (status !== 'stuck') return status;
for (;;) {
if (this.work > this.budget) return 'budget';
if (this.work - startWork > capWork) return 'stuck';
const candidates = [];
for (let i = 0; i < this.N; i++) {
if (st.grid[i] !== UNKNOWN) continue;
const y = (i / this.W) | 0;
const x = i % this.W;
if (st.seenRowVer[i] !== st.rowVer[y] || st.seenColVer[i] !== st.colVer[x]) {
candidates.push(i);
}
}
if (candidates.length === 0) return 'stuck';
const lt = st.lineTotal;
candidates.sort((a, b) => {
const sa = Math.log(lt[(a / this.W) | 0] + 1) + Math.log(lt[this.H + (a % this.W)] + 1);
const sb = Math.log(lt[(b / this.W) | 0] + 1) + Math.log(lt[this.H + (b % this.W)] + 1);
return sa - sb || a - b;
});
let moved = false;
for (const cell of candidates) {
if (this.work > this.budget) return 'budget';
if (this.work - startWork > capWork) return 'stuck';
if (st.grid[cell] !== UNKNOWN) continue;
const y = (cell / this.W) | 0;
const x = cell % this.W;
st.seenRowVer[cell] = st.rowVer[y];
st.seenColVer[cell] = st.colVer[x];
const a = this.trial(st, cell, FILLED);
this.propF[cell] = a.changed;
this.probedStamp[cell] = this.statNodes;
if (a.status === 'solved') {
this.adopt(st, a.st);
return 'solved';
}
if (a.status === 'budget') return 'budget';
const b = this.trial(st, cell, EMPTY);
this.propE[cell] = b.changed;
if (b.status === 'budget') return 'budget';
if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
if (a.status === 'contradiction') {
this.adopt(st, b.st);
moved = true;
if (b.status === 'solved') return 'solved';
continue;
}
if (b.status === 'contradiction') {
this.adopt(st, a.st);
moved = true;
continue;
}
if (b.status === 'solved') {
this.adopt(st, b.st);
return 'solved';
}
let changed = false;
for (let i = 0; i < this.N; i++) {
if (st.grid[i] === UNKNOWN && a.st.grid[i] !== UNKNOWN && a.st.grid[i] === b.st.grid[i]) {
this.setCell(st, i, a.st.grid[i]);
changed = true;
}
}
if (changed) {
moved = true;
status = this.propagate(st);
if (status !== 'stuck') return status;
}
}
this.noteBest(st);
if (!moved) return 'stuck';
}
}
lineSupports(st, lineId) {
const isRow = lineId < this.H;
const L = isRow ? this.W : this.H;
const clue = isRow ? this.rows[lineId] : this.cols[lineId - this.H];
const buf = this.lineBuf;
this.readLine(st, lineId, buf);
this.work += this.lineWork(L, clue.length, 1);
const total = this.dp.solve(buf, L, clue, this.lineOut);
return {
total,
fillSup: Float64Array.from(this.dp.fillSup.subarray(0, L)),
emptySup: Float64Array.from(this.dp.emptySup.subarray(0, L)),
};
}
enumerateLine(st, lineId, cap) {
const isRow = lineId < this.H;
const L = isRow ? this.W : this.H;
const clue = isRow ? this.rows[lineId] : this.cols[lineId - this.H];
const k = clue.length;
const cells = new Int8Array(L);
this.readLine(st, lineId, cells);
const results = [];
const cur = new Int8Array(L).fill(EMPTY);
const rec = (j, pos) => {
if (results.length > cap) return;
if (j === k) {
for (let i = pos; i < L; i++) if (cells[i] === FILLED) return;
results.push(Int8Array.from(cur));
return;
}
const len = clue[j];
let minRest = 0;
for (let t = j; t < k; t++) minRest += clue[t] + (t > j ? 1 : 0);
for (let s = pos; s + minRest <= L; s++) {
let ok = true;
for (let i = pos; i < s; i++) if (cells[i] === FILLED) { ok = false; break; }
if (!ok) break;
for (let i = s; i < s + len; i++) if (cells[i] === EMPTY) { ok = false; break; }
if (ok && s + len < L && cells[s + len] === FILLED) ok = false;
if (!ok) continue;
for (let i = s; i < s + len; i++) cur[i] = FILLED;
rec(j + 1, s + len + 1);
for (let i = s; i < s + len; i++) cur[i] = EMPTY;
if (results.length > cap) return;
}
};
rec(0, 0);
return results.length > cap ? null : results;
}
batchRec(st, batch, idx) {
if (this.work > this.budget) return null;
if (idx >= batch.length) return this.search(st);
const { cell, fav } = batch[idx];
const child = this.cloneState(st);
this.setCell(child, cell, fav);
const status = this.propagate(child);
this.noteBest(child);
if (status === 'solved') return child.grid;
if (status === 'stuck') {
const r = this.batchRec(child, batch, idx + 1);
if (r) return r;
}
if (this.work > this.budget) return null;
const child2 = this.cloneState(st);
this.setCell(child2, cell, fav === FILLED ? EMPTY : FILLED);
return this.search(child2);
}
probeCells(st, cells, capWork) {
const startWork = this.work;
for (let round = 0; round < 4; round++) {
let progressed = false;
for (const cell of cells) {
if (this.work > this.budget || this.work - startWork > capWork) return 'stuck';
if (st.grid[cell] !== UNKNOWN) continue;
const y = (cell / this.W) | 0;
const x = cell % this.W;
if (st.seenRowVer[cell] === st.rowVer[y] && st.seenColVer[cell] === st.colVer[x]) continue;
st.seenRowVer[cell] = st.rowVer[y];
st.seenColVer[cell] = st.colVer[x];
const tf = this.trial(st, cell, FILLED);
this.propF[cell] = tf.changed;
this.probedStamp[cell] = this.statNodes;
if (tf.status === 'solved') {
this.adopt(st, tf.st);
return 'solved';
}
if (tf.status === 'budget') return 'stuck';
const te = this.trial(st, cell, EMPTY);
this.propE[cell] = te.changed;
if (te.status === 'budget') return 'stuck';
if (tf.status === 'contradiction' && te.status === 'contradiction') return 'contradiction';
if (tf.status === 'contradiction') {
this.adopt(st, te.st);
progressed = true;
if (te.status === 'solved') return 'solved';
continue;
}
if (te.status === 'contradiction') {
this.adopt(st, tf.st);
progressed = true;
continue;
}
if (te.status === 'solved') {
this.adopt(st, te.st);
return 'solved';
}
if (this.branchTrials) this.branchTrials.set(cell, { f: tf.st, e: te.st });
let both = 0;
for (let i = 0; i < this.N; i++) {
const a = tf.st.grid[i];
if (a !== UNKNOWN && a === te.st.grid[i] && st.grid[i] === UNKNOWN) {
this.setCell(st, i, a);
both++;
}
}
if (both > 0) {
const s = this.propagate(st);
if (s !== 'stuck') return s;
progressed = true;
}
}
if (!progressed) break;
}
return st.unknown === 0 ? 'solved' : 'stuck';
}
probeSelection(st, k) {
const lines = [];
for (let line = 0; line < this.H + this.W; line++) {
const isRow = line < this.H;
const L = isRow ? this.W : this.H;
let unk = 0;
for (let i = 0; i < L; i++) {
const idx = isRow ? line * this.W + i : i * this.W + (line - this.H);
if (st.grid[idx] === UNKNOWN) unk++;
}
if (unk > 0) lines.push({ line, total: st.lineTotal[line] });
}
lines.sort((a, b) => {
const va = this.phaseViolated && this.phaseViolated.has(a.line) ? 0 : 1;
const vb = this.phaseViolated && this.phaseViolated.has(b.line) ? 0 : 1;
return va - vb || a.total - b.total || a.line - b.line;
});
const picked = new Set();
const cells = [];
for (const { line } of lines.slice(0, 14)) {
const isRow = line < this.H;
const L = isRow ? this.W : this.H;
const lineCells = [];
for (let i = 0; i < L; i++) {
const idx = isRow ? line * this.W + i : i * this.W + (line - this.H);
if (st.grid[idx] === UNKNOWN && !picked.has(idx)) lineCells.push(idx);
}
lineCells.sort((a, b) => Math.abs(this.beliefR(st, b)) - Math.abs(this.beliefR(st, a)) || a - b);
for (const c of lineCells) {
picked.add(c);
cells.push(c);
}
if (cells.length >= k) break;
}
const confident = [];
for (let i = 0; i < this.N; i++) if (st.grid[i] === UNKNOWN && !picked.has(i)) confident.push(i);
confident.sort((a, b) => Math.abs(this.beliefR(st, b)) - Math.abs(this.beliefR(st, a)) || a - b);
for (const c of confident.slice(0, 16)) cells.push(c);
return cells.slice(0, k + 16);
}
searchLite(st, depth = 0) {
if (this.work > this.budget) return null;
const status = this.propagate(st);
if (status === 'solved') return st.grid;
if (status !== 'stuck') return null;
this.statNodes++;
let bestLine = -1;
let bestTotal = Infinity;
for (let l = 0; l < this.H + this.W; l++) {
const t = st.lineTotal[l];
if (t >= 2 && t < bestTotal) {
const isRow = l < this.H;
const L = isRow ? this.W : this.H;
let hasU = false;
for (let i = 0; i < L; i++) {
const v = isRow ? st.grid[l * this.W + i] : st.grid[i * this.W + (l - this.H)];
if (v === UNKNOWN) { hasU = true; break; }
}
if (hasU) {
bestTotal = t;
bestLine = l;
}
}
}
if (bestLine >= 0 && bestTotal <= 48) {
const arrangements = this.enumerateLine(st, bestLine, 64);
if (arrangements && arrangements.length >= 2) {
const isRow = bestLine < this.H;
const L = isRow ? this.W : this.H;
const scored = arrangements.map((arr) => {
let score = 0;
for (let i = 0; i < L; i++) {
const idx = isRow ? bestLine * this.W + i : i * this.W + (bestLine - this.H);
if (st.grid[idx] !== UNKNOWN) continue;
score += (arr[i] === FILLED ? this.beliefR(st, idx) : -this.beliefR(st, idx)) * 2;
if (this.phaseGrid && arr[i] === this.phaseGrid[idx]) score += 10;
}
return { arr, score };
});
scored.sort((a, b) => b.score - a.score);
for (const { arr } of scored) {
if (this.work > this.budget) return null;
const child = this.cloneState(st, true);
child.seenRowVer = child.seenRowVer.slice();
child.seenColVer = child.seenColVer.slice();
child.msgR = child.msgR.slice();
child.msgC = child.msgC.slice();
child.rmsgR = child.rmsgR.slice();
child.rmsgC = child.rmsgC.slice();
for (let i = 0; i < L; i++) {
const idx = isRow ? bestLine * this.W + i : i * this.W + (bestLine - this.H);
if (child.grid[idx] === UNKNOWN) this.setCell(child, idx, arr[i]);
}
const r = this.searchLite(child, depth + 1);
if (r) {
st.grid.set(child.grid);
return st.grid;
}
}
return null;
}
}
if (bestLine < 0) return null;
const isRow = bestLine < this.H;
const L = isRow ? this.W : this.H;
let cell = -1;
let bestScore = -1;
for (let i = 0; i < L; i++) {
const idx = isRow ? bestLine * this.W + i : i * this.W + (bestLine - this.H);
if (st.grid[idx] !== UNKNOWN) continue;
const y = (idx / this.W) | 0;
const x = idx % this.W;
const rs = this.lineSupports(st, y);
const cs = this.lineSupports(st, this.H + x);
const score = Math.min(rs.fillSup[x] + cs.fillSup[y], rs.emptySup[x] + cs.emptySup[y]);
if (score > bestScore) {
bestScore = score;
cell = idx;
}
}
if (cell < 0) return null;
let order = this.beliefR(st, cell) > 0 ? [FILLED, EMPTY] : [EMPTY, FILLED];
if (this.phaseGrid) order = this.phaseGrid[cell] === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
for (const v of order) {
if (this.work > this.budget) return null;
const child = this.cloneState(st, true);
child.seenRowVer = child.seenRowVer.slice();
child.seenColVer = child.seenColVer.slice();
child.msgR = child.msgR.slice();
child.msgC = child.msgC.slice();
child.rmsgR = child.rmsgR.slice();
child.rmsgC = child.rmsgC.slice();
this.setCell(child, cell, v);
const r = this.searchLite(child, depth + 1);
if (r) {
st.grid.set(child.grid);
return st.grid;
}
}
return null;
}
search(st, depth = 0) {
if (this.work > this.budget) return null;
let status = this.propagate(st);
this.noteBest(st);
if (status === 'solved') return st.grid;
if (status !== 'stuck') return null;
this.statNodes++;
if (DEBUG && this.statNodes % 20 === 0) log('  node', this.statNodes, 'unk', st.unknown, 'work', this.work, 'bestUnk', this.bestUnknown);
if (st.unknown > 300) {
if (depth % 3 === 0) this.bpRun(st, 4, 0.3, true);
this.branchTrials = new Map();
status = 'stuck';
for (let pr = 0; pr < 2 && status === 'stuck' && this.work <= this.budget; pr++) {
const before = st.unknown;
status = this.probeCells(st, this.probeSelection(st, 64), 300000);
if (st.unknown === before) break;
}
} else {
status = this.probe(st, 800000);
}
this.noteBest(st);
if (status === 'solved') return st.grid;
if (status !== 'stuck') return null;
if (this.work > this.budget) return null;
let bestLine = -1;
let bestTotal = Infinity;
for (let l = 0; l < this.H + this.W; l++) {
const t = st.lineTotal[l];
if (t >= 2 && t < bestTotal) {
const isRow = l < this.H;
const L = isRow ? this.W : this.H;
let hasU = false;
for (let i = 0; i < L; i++) {
const v = isRow ? st.grid[l * this.W + i] : st.grid[i * this.W + (l - this.H)];
if (v === UNKNOWN) { hasU = true; break; }
}
if (hasU) {
bestTotal = t;
bestLine = l;
}
}
}
if (bestLine >= 0 && bestTotal <= 128) {
const arrangements = this.enumerateLine(st, bestLine, 160);
if (arrangements && arrangements.length >= 2) {
const isRow = bestLine < this.H;
const L = isRow ? this.W : this.H;
const scored = arrangements.map((arr) => {
let score = 0;
for (let i = 0; i < L; i++) {
const idx = isRow ? bestLine * this.W + i : i * this.W + (bestLine - this.H);
if (st.grid[idx] !== UNKNOWN) continue;
score += arr[i] === FILLED ? this.propF[idx] : this.propE[idx];
score += (arr[i] === FILLED ? this.beliefR(st, idx) : -this.beliefR(st, idx)) * 4;
if (this.phaseGrid && arr[i] === this.phaseGrid[idx]) score += 40;
}
return { arr, score };
});
scored.sort((p, q) => q.score - p.score);
for (const { arr } of scored) {
if (this.work > this.budget) return null;
const child = this.cloneState(st);
for (let i = 0; i < L; i++) {
const idx = isRow ? bestLine * this.W + i : i * this.W + (bestLine - this.H);
if (child.grid[idx] === UNKNOWN) this.setCell(child, idx, arr[i]);
}
const r = this.search(child, depth + 1);
if (r) {
st.grid.set(child.grid);
return st.grid;
}
}
return null;
}
}
let bestScore = -1;
const scoredCells = [];
for (let i = 0; i < this.N; i++) {
if (st.grid[i] !== UNKNOWN || this.probedStamp[i] !== this.statNodes) continue;
const score = Math.min(this.propF[i], this.propE[i]) * 4096 + this.propF[i] + this.propE[i];
scoredCells.push({ i, score });
if (score > bestScore) bestScore = score;
}
let bestCell;
if (scoredCells.length > 0) {
const nearBest = scoredCells.filter((c) => c.score >= bestScore * 0.92);
bestCell = nearBest[(this.rnd() * nearBest.length) | 0].i;
} else {
let bestAbs = Infinity;
bestCell = -1;
for (let i = 0; i < this.N; i++) {
if (st.grid[i] !== UNKNOWN) continue;
const a = Math.abs(this.beliefR(st, i));
if (a < bestAbs) {
bestAbs = a;
bestCell = i;
}
}
if (bestCell < 0) return null;
}
const y = (bestCell / this.W) | 0;
const x = bestCell % this.W;
const rs = this.lineSupports(st, y);
const cs = this.lineSupports(st, this.H + x);
const fScore = Math.log(rs.fillSup[x] + 1) + Math.log(cs.fillSup[y] + 1) + this.beliefR(st, bestCell);
const eScore = Math.log(rs.emptySup[x] + 1) + Math.log(cs.emptySup[y] + 1) - this.beliefR(st, bestCell);
let order = fScore >= eScore ? [FILLED, EMPTY] : [EMPTY, FILLED];
if (Math.abs(fScore - eScore) < 1.5 && this.rnd() < 0.3) order = [order[1], order[0]];
if (this.phaseGrid) {
const pv = this.phaseGrid[bestCell];
order = pv === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
}
const btSaved = this.branchTrials ? this.branchTrials.get(bestCell) : null;
for (const v of order) {
if (this.work > this.budget) return null;
let child = null;
const bt = btSaved;
if (bt) {
child = v === FILLED ? bt.f : bt.e;
child.seenRowVer = child.seenRowVer.slice();
child.seenColVer = child.seenColVer.slice();
child.msgR = child.msgR.slice();
child.msgC = child.msgC.slice();
child.rmsgR = child.rmsgR.slice();
child.rmsgC = child.rmsgC.slice();
} else {
child = this.cloneState(st);
this.setCell(child, bestCell, v);
}
const r = this.search(child, depth + 1);
if (r) {
st.grid.set(child.grid);
return st.grid;
}
}
return null;
}
solve(budget) {
this.budget = budget;
this.work = 0;
this.bestGrid = null;
this.bestUnknown = Infinity;
if (!this.locked) {
const st0 = this.newState();
this.propagate(st0);
this.locked = new Uint8Array(this.N);
for (let i = 0; i < this.N; i++) if (st0.grid[i] !== UNKNOWN) this.locked[i] = 1;
}
if (this.resumeGrid && this.resumeUnknown < this.N * 0.3) {
const mask = new Uint8Array(this.N);
for (let i = 0; i < this.N; i++) if (this.resumeGrid[i] === UNKNOWN) mask[i] = 1;
const rst = this.stateFromGrid(this.resumeGrid, mask, null, null);
const savedBudget = this.budget;
this.budget = Math.floor(budget * 0.25);
const rr = this.search(rst);
this.budget = savedBudget;
if (rr && this.verify(rr)) return { solved: true, grid: rr, unknown: 0, work: this.work };
if (this.work >= this.budget) {
const grid = this.bestGrid ?? this.resumeGrid;
let unknown = 0;
for (let i = 0; i < this.N; i++) if (grid[i] === UNKNOWN) unknown++;
if (unknown < this.resumeUnknown) {
this.resumeGrid = grid.slice();
this.resumeUnknown = unknown;
}
return { solved: false, grid, unknown, work: this.work };
}
}
const st = this.newState();
let status = this.propagate(st);
this.noteBest(st);
if (status === 'solved') return { solved: true, grid: st.grid, unknown: 0, work: this.work };
if (status === 'contradiction') return { solved: false, grid: st.grid, unknown: st.unknown, work: this.work };
if (st.unknown > 900) {
let cur = st;
for (let round = 0; round < 3; round++) {
const remaining = this.budget - this.work;
if (remaining <= 0) break;
const g = this.bpLocalPhase(cur, Math.floor(remaining * 0.55));
if (g) return { solved: true, grid: g, unknown: 0, work: this.work };
log('  BP+LS phase failed, unk', cur.unknown, 'work', this.work);
let r = null;
for (let attempt = 0; attempt < 3 && this.work < this.budget; attempt++) {
this.rnd = mulberry32((this.seed ^ (attempt * 0x9e3779b9) ^ (round * 0x85ebca6b)) >>> 0);
const savedBudget = this.budget;
this.budget = Math.min(savedBudget, this.work + Math.max(800000, Math.floor((savedBudget - this.work) * 0.5)));
r = this.search(cur);
this.budget = savedBudget;
if (r) break;
}
if (r && this.verify(r)) return { solved: true, grid: r, unknown: 0, work: this.work };
if (!this.bestGrid || this.work >= this.budget) break;
const mask = new Uint8Array(this.N);
for (let i = 0; i < this.N; i++) if (this.bestGrid[i] === UNKNOWN) mask[i] = 1;
const next = this.stateFromGrid(this.bestGrid, mask, cur.msgR, cur.msgC);
next.rmsgR.set(cur.rmsgR);
next.rmsgC.set(cur.rmsgC);
const s2 = this.propagate(next);
if (s2 === 'solved') return { solved: true, grid: next.grid, unknown: 0, work: this.work };
if (s2 !== 'stuck') break;
if (next.unknown >= cur.unknown) break;
cur = next;
}
} else {
const r = this.search(st);
if (r && this.verify(r)) return { solved: true, grid: r, unknown: 0, work: this.work };
if (this.work <= this.budget) {
const g = this.bpLocalPhase(st, this.budget - this.work);
if (g) return { solved: true, grid: g, unknown: 0, work: this.work };
}
}
const grid = this.bestGrid ?? st.grid;
let unknown = 0;
for (let i = 0; i < this.N; i++) if (grid[i] === UNKNOWN) unknown++;
if (unknown < (this.resumeUnknown ?? Infinity)) {
this.resumeGrid = grid.slice();
this.resumeUnknown = unknown;
}
return { solved: false, grid, unknown, work: this.work };
}
}
function gridText(puzzle, grid) {
const out = [];
for (let y = 0; y < puzzle.height; y++) {
let row = '';
for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
out.push(row);
}
return out.join('\n') + '\n';
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({
id,
puzzle: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
solved: false,
grid: null,
unknown: Infinity,
solver: null,
}));
const order = [...puzzles].sort(
(a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height,
);
for (const p of puzzles) {
mkdirSync(join(O, p.id), { recursive: true });
writeFileSync(join(O, p.id, 'solution.txt'), gridText(p.puzzle, new Int8Array(p.puzzle.width * p.puzzle.height)));
}
let remaining = TOTAL_WORK;
const weight = (p) => Math.pow(p.puzzle.width * p.puzzle.height, 1.3);
for (let pass = 0; pass < 4; pass++) {
const todo = order.filter((p) => !p.solved);
if (todo.length === 0 || remaining <= 0) break;
if (pass > 0) todo.sort((a, b) => a.unknown - b.unknown);
let weightSum = todo.reduce((s, p) => s + weight(p), 0);
for (const p of todo) {
if (remaining <= 0) break;
const share = Math.floor((remaining * weight(p)) / weightSum);
weightSum -= weight(p);
const budget = Math.max(share, 1000000);
if (!p.solver) p.solver = new Solver(p.puzzle);
const r = p.solver.solve(budget);
remaining -= r.work;
log(p.id, `pass${pass}`, r.solved ? 'SOLVED' : `unsolved unk=${r.unknown}`, `work=${r.work}`, `left=${remaining}`, `hit=${p.solver.statHit} miss=${p.solver.statMiss}`);
if (r.solved) {
p.solved = true;
p.grid = r.grid;
p.unknown = 0;
writeFileSync(join(O, p.id, 'solution.txt'), gridText(p.puzzle, r.grid));
} else if (r.unknown < p.unknown) {
p.grid = r.grid;
p.unknown = r.unknown;
}
}
}
for (const p of puzzles) {
mkdirSync(join(O, p.id), { recursive: true });
const grid = p.grid ?? new Int8Array(p.puzzle.width * p.puzzle.height);
writeFileSync(join(O, p.id, 'solution.txt'), gridText(p.puzzle, grid));
}
