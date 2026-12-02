// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Written from scratch: exact DP line solver (forced cells via prefix/suffix
// feasibility), queue propagation over rows and columns, failed-literal
// probing, then depth-first search with a look-ahead branch order.
// Deterministic: the search is budgeted by work units (line solves) only,
// never by the wall clock, so two executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;
const COUNT_CAP = 10000;
const ABORT = Symbol('abort');

// ---------------------------------------------------------------------------
// Puzzle solver.
class Puzzle {
  constructor(width, height, rows, cols) {
    this.w = width; this.h = height;
    this.rows = rows; this.cols = cols;
    this.grid = new Int8Array(width * height);
    this.maxN = Math.max(width, height);
    this.maxK = 0;
    for (const c of rows) this.maxK = Math.max(this.maxK, c.length);
    for (const c of cols) this.maxK = Math.max(this.maxK, c.length);
    const S = this.maxN + 1;
    this.S = S;
    // Reused scratch: flat (maxK+1) x (maxN+1) tables.
    this.pref = new Uint8Array((this.maxK + 1) * S);
    this.suff = new Uint8Array((this.maxK + 1) * S);
    this.cp = new Float64Array((this.maxK + 1) * S);
    this.cs = new Float64Array((this.maxK + 1) * S);
    this.preEmpty = new Int32Array(this.maxN + 1);
    this.diffArr = new Int32Array(this.maxN + 1);
    this.lineBuf = new Int8Array(this.maxN);
    this.forcedBuf = new Int8Array(this.maxN);
    // Propagation queue: line ids 0..h-1 rows, h..h+w-1 cols.
    this.queue = new Int32Array(width + height);
    this.dirty = new Uint8Array(width + height);
    this.lineSolves = 0;
    this.cacheHits = 0;
    // Per-line cache: lineSolve is a pure function of (clue, known pattern),
    // and the same patterns recur across probes and sibling branches.
    // Each slot holds the last pattern and its forced result (null = contradiction).
    this.rowCache = Array.from({ length: height }, () => ({ pat: null, forced: null }));
    this.colCache = Array.from({ length: width }, () => ({ pat: null, forced: null }));
    this.dfsNodes = 0;
    this.probeRounds = 0;
    this.probeProps = 0;
    this.lastUnknown = 0;
  }

  // Exact line solve. clue: block lengths; line: Int8Array length n.
  // Writes forced cells into out (0/1/2). Returns false on contradiction.
  lineSolve(clue, line, n, out) {
    const k = clue.length;
    const S = this.S;
    const pref = this.pref, suff = this.suff;
    // Flat reused tables: clear, since the loops below do not write the
    // boundary cells pref[j][0] and suff[j][n].
    pref.fill(0);
    suff.fill(0);
    const preEmpty = this.preEmpty;
    preEmpty[0] = 0;
    for (let i = 0; i < n; i++) preEmpty[i + 1] = preEmpty[i] + (line[i] === EMPTY ? 1 : 0);
    const noEmpty = (a, b) => preEmpty[b + 1] - preEmpty[a] === 0;

    pref[0] = 1;
    for (let i = 1; i <= n; i++) pref[i] = (pref[i - 1] && line[i - 1] !== FILLED) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const b = clue[j - 1];
      const base = j * S, prev = (j - 1) * S;
      for (let i = 1; i <= n; i++) {
        let v = 0;
        if (pref[base + i - 1] && line[i - 1] !== FILLED) v = 1;
        else {
          const s = i - b;
          if (s >= 0 && noEmpty(s, i - 1) && (s === 0 || line[s - 1] !== FILLED) && pref[prev + (s === 0 ? 0 : s - 1)]) v = 1;
        }
        pref[base + i] = v;
      }
    }
    suff[k * S + n] = 1;
    for (let i = n - 1; i >= 0; i--) suff[k * S + i] = (suff[k * S + i + 1] && line[i] !== FILLED) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const b = clue[j];
      const base = j * S, next = (j + 1) * S;
      for (let i = n - 1; i >= 0; i--) {
        let v = 0;
        if (suff[base + i + 1] && line[i] !== FILLED) v = 1;
        else {
          const e = i + b - 1;
          if (e < n && noEmpty(i, e) && (e === n - 1 || line[e + 1] !== FILLED) && suff[next + (e + 2 > n ? n : e + 2)]) v = 1;
        }
        suff[base + i] = v;
      }
    }
    if (!pref[k * S + n]) return false;
    // Possible-filled via one pass over placements, marked with a
    // difference array: a placement (block j at [s,e]) is valid when the
    // cells are not known-empty, the separators are not known-filled, and
    // the blocks before/after fit (pref/suff). O(k*n) total.
    const diff = this.diffArr;
    diff.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const b = clue[j];
      for (let s = 0; s + b <= n; s++) {
        const e = s + b - 1;
        if (!noEmpty(s, e)) continue;
        if (s > 0 && line[s - 1] === FILLED) continue;
        if (e < n - 1 && line[e + 1] === FILLED) continue;
        if (!pref[j * S + (s === 0 ? 0 : s - 1)]) continue;
        if (!suff[(j + 1) * S + (e + 2 > n ? n : e + 2)]) continue;
        diff[s]++;
        diff[e + 1]--;
      }
    }
    let running = 0;
    for (let i = 0; i < n; i++) {
      running += diff[i];
      const canFilled = running > 0;
      if (line[i] !== UNKNOWN) { out[i] = line[i]; continue; }
      let canEmpty = false;
      for (let j = 0; j <= k; j++) if (pref[j * S + i] && suff[j * S + i + 1]) { canEmpty = true; break; }
      if (!canEmpty && !canFilled) return false;
      out[i] = canFilled && !canEmpty ? FILLED : (canEmpty && !canFilled ? EMPTY : UNKNOWN);
    }
    return true;
  }

  // Counting DP for the branch order: capped placement counts per cell.
  // Returns { total, filled, empty } (Float64Arrays over line positions).
  lineCount(clue, line, n) {
    const k = clue.length;
    const S = this.S;
    const cp = this.cp, cs = this.cs;
    cp.fill(0);
    cs.fill(0);
    const preEmpty = this.preEmpty;
    preEmpty[0] = 0;
    for (let i = 0; i < n; i++) preEmpty[i + 1] = preEmpty[i] + (line[i] === EMPTY ? 1 : 0);
    const noEmpty = (a, b) => preEmpty[b + 1] - preEmpty[a] === 0;
    const cap = (x) => (x > COUNT_CAP ? COUNT_CAP : x);

    cp[0] = 1;
    for (let i = 1; i <= n; i++) cp[i] = line[i - 1] !== FILLED ? cp[i - 1] : 0;
    for (let j = 1; j <= k; j++) {
      const b = clue[j - 1];
      const base = j * S, prev = (j - 1) * S;
      for (let i = 1; i <= n; i++) {
        let v = line[i - 1] !== FILLED ? cp[base + i - 1] : 0;
        const s = i - b;
        if (s >= 0 && noEmpty(s, i - 1) && (s === 0 || line[s - 1] !== FILLED)) {
          v += cp[prev + (s === 0 ? 0 : s - 1)];
        }
        cp[base + i] = cap(v);
      }
    }
    cs[k * S + n] = 1;
    for (let i = n - 1; i >= 0; i--) cs[k * S + i] = line[i] !== FILLED ? cs[k * S + i + 1] : 0;
    for (let j = k - 1; j >= 0; j--) {
      const b = clue[j];
      const base = j * S, next = (j + 1) * S;
      for (let i = n - 1; i >= 0; i--) {
        let v = line[i] !== FILLED ? cs[base + i + 1] : 0;
        const e = i + b - 1;
        if (e < n && noEmpty(i, e) && (e === n - 1 || line[e + 1] !== FILLED)) {
          v += cs[next + (e + 2 > n ? n : e + 2)];
        }
        cs[base + i] = cap(v);
      }
    }
    const total = cp[k * S + n];
    const filled = new Float64Array(n);
    const empty = new Float64Array(n);
    for (let i = 0; i < n; i++) {
      if (line[i] !== UNKNOWN) continue;
      let ce = 0;
      for (let j = 0; j <= k; j++) ce += cp[j * S + i] * cs[j * S + i + 1];
      empty[i] = cap(ce);
      let cf = 0;
      for (let j = 0; j < k; j++) {
        const b = clue[j];
        const sMin = Math.max(0, i - b + 1), sMax = Math.min(i, n - b);
        for (let s = sMin; s <= sMax; s++) {
          const e = s + b - 1;
          if (!noEmpty(s, e)) continue;
          if (s > 0 && line[s - 1] === FILLED) continue;
          if (e < n - 1 && line[e + 1] === FILLED) continue;
          cf += cp[j * S + (s === 0 ? 0 : s - 1)] * cs[(j + 1) * S + (e + 2 > n ? n : e + 2)];
          if (cf >= COUNT_CAP) break;
        }
        if (cf >= COUNT_CAP) break;
      }
      filled[i] = cap(cf);
    }
    return { total, filled, empty };
  }

  // Cached line solve: returns false on contradiction, else fills out.
  // Only real DP solves consume budget; cache hits are ~100 ops.
  cachedLineSolve(cache, clue, line, n, out) {
    const pat = cache.pat;
    if (pat !== null) {
      let same = true;
      for (let i = 0; i < n; i++) if (pat[i] !== line[i]) { same = false; break; }
      if (same) {
        this.cacheHits++;
        if (cache.forced === null) return false;
        out.set(cache.forced);
        return true;
      }
    }
    this.lineSolves++;
    this.budget.lineSolves++;
    const ok = this.lineSolve(clue, line, n, out);
    cache.pat = line.slice();
    cache.forced = ok ? out.slice() : null;
    return ok;
  }

  // Solve one line of grid, applying forced cells and enqueueing crossing
  // lines. Returns false on contradiction.
  solveRow(grid, y, qTail) {
    const { w, h } = this;
    const base = y * w;
    for (let x = 0; x < w; x++) this.lineBuf[x] = grid[base + x];
    if (!this.cachedLineSolve(this.rowCache[y], this.rows[y], this.lineBuf, w, this.forcedBuf)) return -1;
    for (let x = 0; x < w; x++) {
      if (this.forcedBuf[x] !== UNKNOWN && grid[base + x] === UNKNOWN) {
        grid[base + x] = this.forcedBuf[x];
        this.lastUnknown--;
        const id = h + x;
        if (!this.dirty[id]) { this.dirty[id] = 1; qTail.push(id); }
      }
    }
    return 0;
  }

  solveCol(grid, x, qTail) {
    const { w, h } = this;
    for (let y = 0; y < h; y++) this.lineBuf[y] = grid[y * w + x];
    if (!this.cachedLineSolve(this.colCache[x], this.cols[x], this.lineBuf, h, this.forcedBuf)) return -1;
    for (let y = 0; y < h; y++) {
      if (this.forcedBuf[y] !== UNKNOWN && grid[y * w + x] === UNKNOWN) {
        grid[y * w + x] = this.forcedBuf[y];
        this.lastUnknown--;
        if (!this.dirty[y]) { this.dirty[y] = 1; qTail.push(y); }
      }
    }
    return 0;
  }

  // Propagate from the seeded lines only. unknownIn: unknown cells in grid.
  // Returns 'solved' | 'stuck' | 'contradiction'. Sets this.lastUnknown.
  propagate(grid, seeds, unknownIn) {
    const { w, h } = this;
    this.lastUnknown = unknownIn;
    // Fresh queue each call: a line can be processed, then re-enqueued
    // later, so total pushes exceed w+h.
    const q = [];
    this.dirty.fill(0);
    for (const id of seeds) {
      if (!this.dirty[id]) { this.dirty[id] = 1; q.push(id); }
    }
    let head = 0;
    while (head < q.length) {
      const id = q[head++];
      this.dirty[id] = 0;
      if (id < h) {
        if (this.solveRow(grid, id, q) < 0) return 'contradiction';
      } else {
        if (this.solveCol(grid, id - h, q) < 0) return 'contradiction';
      }
    }
    return this.lastUnknown === 0 ? 'solved' : 'stuck';
  }

  // The line with the fewest unknown cells. Returns { isRow, idx, unknown }
  // or null when no unknown cell exists.
  mostConstrainedLine(grid) {
    const { w, h } = this;
    let best = null, bestU = Infinity;
    for (let y = 0; y < h; y++) {
      let u = 0;
      const base = y * w;
      for (let x = 0; x < w; x++) if (grid[base + x] === UNKNOWN) u++;
      if (u > 0 && u < bestU) { bestU = u; best = { isRow: true, idx: y, unknown: u }; }
    }
    for (let x = 0; x < w; x++) {
      let u = 0;
      for (let y = 0; y < h; y++) if (grid[y * w + x] === UNKNOWN) u++;
      if (u > 0 && u < bestU) { bestU = u; best = { isRow: false, idx: x, unknown: u }; }
    }
    return best;
  }

  readLine(grid, isRow, idx, n) {
    if (isRow) {
      const base = idx * this.w;
      for (let x = 0; x < n; x++) this.lineBuf[x] = grid[base + x];
    } else {
      for (let y = 0; y < n; y++) this.lineBuf[y] = grid[y * this.w + idx];
    }
  }

  countUnknown(grid) {
    let u = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
    return u;
  }

  // Failed-literal probing on the most constrained line. grid is propagated
  // and stuck on entry. Returns 'solved' | 'contradiction' | ABORT, or
  // { forced: true } when a cell was forced (grid re-propagated), or
  // { branch: { idx, filledFirst } } when nothing was forced.
  probe(grid) {
    const { w, h } = this;
    this.probeRounds++;
    const baseUnknown = this.countUnknown(grid);
    const line = this.mostConstrainedLine(grid);
    if (!line) return 'solved';
    const n = line.isRow ? w : h;
    this.readLine(grid, line.isRow, line.idx, n);
    const clue = line.isRow ? this.rows[line.idx] : this.cols[line.idx];
    const cells = [];
    for (let i = 0; i < n; i++) if (this.lineBuf[i] === UNKNOWN) cells.push(i);
    // Probe at most 12 cells of the line per round.
    const probeCells = cells.slice(0, 12);
    let bestBranch = null, bestScore = -1, bestMin = -1;
    for (const i of probeCells) {
      const idx = line.isRow ? line.idx * w + i : i * w + line.idx;
      const res = [0, 0]; // unknown left after the FILLED / EMPTY probe
      let contraF = false, contraE = false;
      for (let vi = 0; vi < 2; vi++) {
        const v = vi === 0 ? FILLED : EMPTY;
        if (this.budget.lineSolves > this.budget.maxLineSolves) return ABORT;
        const g2 = grid.slice();
        g2[idx] = v;
        this.probeProps++;
        const seeds = line.isRow ? [line.idx, h + i] : [i, h + line.idx];
        const st = this.propagate(g2, seeds, baseUnknown - 1);
        if (st === 'contradiction') {
          if (v === FILLED) contraF = true; else contraE = true;
        } else if (st === 'solved') {
          grid.set(g2);
          return 'solved';
        } else {
          res[vi] = this.lastUnknown;
        }
      }
      if (contraF && contraE) return 'contradiction';
      if (contraF || contraE) {
        // The other value is forced.
        const forced = contraF ? EMPTY : FILLED;
        grid[idx] = forced;
        const seeds = line.isRow ? [line.idx, h + i] : [i, h + line.idx];
        const st = this.propagate(grid, seeds, baseUnknown - 1);
        if (st === 'contradiction') return 'contradiction';
        if (st === 'solved') return 'solved';
        return { forced: true };
      }
      // Neither contradicts: progress = cells each probe resolved.
      const progFilled = baseUnknown - res[0];
      const progEmpty = baseUnknown - res[1];
      const score = progFilled + progEmpty;
      const mn = Math.min(progFilled, progEmpty);
      if (score > bestScore || (score === bestScore && mn > bestMin)) {
        bestScore = score; bestMin = mn;
        bestBranch = { idx, filledFirst: progFilled >= progEmpty };
      }
    }
    if (bestBranch) return { branch: bestBranch };
    // Fallback: counting split on the same line (re-read: probes reused the buffer).
    this.readLine(grid, line.isRow, line.idx, n);
    const { filled, empty } = this.lineCount(clue, this.lineBuf, n);
    let bi = -1, bs = Infinity, bm = -1, ff = true;
    for (let i = 0; i < n; i++) {
      if (this.lineBuf[i] !== UNKNOWN) continue;
      const f = filled[i], e = empty[i];
      if (f === 0 && e === 0) continue;
      const mx = Math.max(f, e), mn = Math.min(f, e);
      if (mx < bs || (mx === bs && mn > bm)) { bs = mx; bm = mn; bi = i; ff = f >= e; }
    }
    if (bi < 0) bi = cells[0];
    const idx = line.isRow ? line.idx * w + bi : bi * w + line.idx;
    return { branch: { idx, filledFirst: ff } };
  }

  // Full probing: try both values for every unknown cell (row-major),
  // forcing the opposite when one side contradicts. Applies forced cells
  // immediately and re-propagates. Returns { forced, status } where status
  // is 'solved' | 'contradiction' | 'abort' | 'stuck'.
  fullProbe(grid) {
    const { w, h } = this;
    let forced = 0;
    let unknown = this.countUnknown(grid);
    for (let idx = 0; idx < grid.length; idx++) {
      if (grid[idx] === UNKNOWN) {
        const y = Math.floor(idx / w), x = idx % w;
        let contraF = false, contraE = false;
        for (let vi = 0; vi < 2; vi++) {
          const v = vi === 0 ? FILLED : EMPTY;
          if (this.budget.lineSolves > this.budget.maxLineSolves) return { forced, status: 'abort' };
          const g2 = grid.slice();
          g2[idx] = v;
          this.probeProps++;
          const st = this.propagate(g2, [y, h + x], unknown - 1);
          if (st === 'contradiction') {
            if (v === FILLED) contraF = true; else contraE = true;
          } else if (st === 'solved') {
            grid.set(g2);
            return { forced, status: 'solved' };
          }
        }
        if (contraF && contraE) return { forced, status: 'contradiction' };
        if (contraF || contraE) {
          grid[idx] = contraF ? EMPTY : FILLED;
          forced++;
          const st = this.propagate(grid, [y, h + x], unknown - 1);
          if (st === 'contradiction') return { forced, status: 'contradiction' };
          if (st === 'solved') return { forced, status: 'solved' };
          unknown = this.lastUnknown;
        }
      }
    }
    return { forced, status: 'stuck' };
  }

  dfs(grid, depth, seeds, unknownIn) {
    this.dfsNodes++;
    if (this.budget.lineSolves > this.budget.maxLineSolves || depth > 1500) return ABORT;
    const st = this.propagate(grid, seeds, unknownIn);
    if (st === 'contradiction') return null;
    if (st === 'solved') return grid;
    while (true) {
      const pr = this.probe(grid);
      if (pr === ABORT) return ABORT;
      if (pr === 'contradiction') return null;
      if (pr === 'solved') return grid;
      if (pr.forced) continue;
      const { idx, filledFirst } = pr.branch;
      const unknown = this.countUnknown(grid);
      const order = filledFirst ? [FILLED, EMPTY] : [EMPTY, FILLED];
      const y = Math.floor(idx / this.w), x = idx % this.w;
      for (const v of order) {
        const g2 = grid.slice();
        g2[idx] = v;
        const r = this.dfs(g2, depth + 1, [y, this.h + x], unknown - 1);
        if (r === ABORT || r !== null) return r;
        if (this.budget.lineSolves > this.budget.maxLineSolves) return ABORT;
      }
      return null;
    }
  }

  solve(maxLineSolves) {
    this.budget = { lineSolves: 0, maxLineSolves };
    const grid = this.grid;
    const done = (g, solved) => ({ grid: g, solved, lineSolves: this.budget.lineSolves, dfsNodes: this.dfsNodes, probeRounds: this.probeRounds, probeProps: this.probeProps, cacheHits: this.cacheHits });
    let unknown = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
    const seeds = [];
    for (let y = 0; y < this.h; y++) seeds.push(y);
    for (let x = 0; x < this.w; x++) seeds.push(this.h + x);
    const st = this.propagate(grid, seeds, unknown);
    if (st === 'contradiction') return done(grid, false);
    if (st === 'solved') return done(grid, true);
    // Full probing at the root until it forces nothing more: on random
    // puzzles line propagation alone resolves almost nothing, while probing
    // every cell collapses the grid (and accelerates as it fills).
    while (true) {
      const fp = this.fullProbe(grid);
      if (fp.status === 'solved') return done(grid, true);
      if (fp.status === 'contradiction' || fp.status === 'abort') return done(grid, false);
      if (fp.forced === 0) break;
    }
    const r = this.dfs(grid, 0, [], this.countUnknown(grid));
    if (r === ABORT || r === null) return done(grid, false);
    return done(r, true);
  }
}

// ---------------------------------------------------------------------------
// Entry point.
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const DEBUG = process.env.NONOGRAM_DEBUG === '1';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budget in line solves: calibrated so the whole set stays well inside
// the 60 s wall on a 1-CPU sandbox (about a third of it: ~15 s locally).
// A shared global cap stops one hard puzzle from eating the set;
// per-puzzle caps scale with size but leave every big puzzle a real shot.
const GLOBAL_MAX_LINE_SOLVES = 600000;
const globalBudget = { used: 0 };

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  return { id, ...p, cells: p.width * p.height };
});
// Small puzzles first: cheap wins, remaining budget goes to the big ones.
puzzles.sort((a, b) => a.cells - b.cells || (a.id < b.id ? -1 : 1));

for (const p of puzzles) {
  const solver = new Puzzle(p.width, p.height, p.rows, p.cols);
  const perPuzzle = Math.min(150000, 20000 + p.cells * 40);
  const allowed = Math.min(perPuzzle, Math.max(0, GLOBAL_MAX_LINE_SOLVES - globalBudget.used));
  const { grid, solved, lineSolves, dfsNodes, probeRounds, probeProps, cacheHits } = solver.solve(Math.max(0, allowed));
  globalBudget.used += lineSolves;
  if (DEBUG) {
    console.error(`${p.id} ${p.width}x${p.height} solved=${solved} lineSolves=${lineSolves} cacheHits=${cacheHits} dfsNodes=${dfsNodes} probeRounds=${probeRounds} probeProps=${probeProps} global=${globalBudget.used}`);
  }
  mkdirSync(join(O, p.id), { recursive: true });
  writeFileSync(join(O, p.id, 'solution.txt'), gridText(p, grid));
}
if (DEBUG) console.error(`global line solves used: ${globalBudget.used}`);
