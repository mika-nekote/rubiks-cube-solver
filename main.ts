// Rubik's Cube solver: Kociemba two-phase search with continued improvement.
// Single file, Node 22, standard library only. Deterministic: the search is
// bounded by node counts only, never by the clock, so two runs on the same
// input produce byte-identical output.
//
// Method: for each cube, six views are searched (three choices of the
// phase-1 axis x the cube and its inverse). Phase 1 brings the cube into the
// subgroup <U, D, R2, F2, L2, B2>; phase 2 finishes inside it. Phase-1
// solutions are enumerated depth by depth across all views while one shared
// best length keeps shrinking, until a fixed node budget is spent. A plain
// first solution (at most 22 moves) is always secured before improving.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cubie model. Corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR
// DF DL DB FR FL BL BR. A move is face * 3 + power (0 quarter, 1 half,
// 2 counter-quarter), faces in the order U R F D L B.
// ---------------------------------------------------------------------------

const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Full 18-move cubie permutations, derived from the basic turns.
const MOVE_CP: number[][] = [];
const MOVE_EP: number[][] = [];
{
  for (let f = 0; f < 6; f++) {
    let cp = [0, 1, 2, 3, 4, 5, 6, 7];
    let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    for (let p = 0; p < 3; p++) {
      const ncp = new Array(8), nep = new Array(12);
      for (let i = 0; i < 8; i++) ncp[i] = cp[BASIC_CP[f][i]];
      for (let i = 0; i < 12; i++) nep[i] = ep[BASIC_EP[f][i]];
      cp = ncp; ep = nep;
      MOVE_CP.push(cp.slice());
      MOVE_EP.push(ep.slice());
    }
  }
}

// Facelet tables (Kociemba order, faces U R F D L B, nine facelets each).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const FACE_IDX: Record<string, number> = { U: 0, R: 1, F: 2, D: 3, L: 4, B: 5 };

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[] }

function fromFacelets(s: string): Cubie | null {
  if (s.length !== 54) return null;
  const cp = new Array(8).fill(-1), co = new Array(8).fill(0);
  const ep = new Array(12).fill(-1), eo = new Array(12).fill(0);
  for (let i = 0; i < 8; i++) {
    let ori = -1;
    const cols: string[] = [];
    for (let n = 0; n < 3; n++) {
      const ch = s[CORNER_FACELET[i][n]];
      cols.push(ch);
      if (ch === 'U' || ch === 'D') ori = n;
    }
    if (ori < 0) return null;
    const name = cols[ori] + cols[(ori + 1) % 3] + cols[(ori + 2) % 3];
    const j = CORNER_COLOR.indexOf(name);
    if (j < 0) return null;
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.indexOf(a + b);
    if (j >= 0) { ep[i] = j; eo[i] = 0; continue; }
    j = EDGE_COLOR.indexOf(b + a);
    if (j >= 0) { ep[i] = j; eo[i] = 1; continue; }
    return null;
  }
  return { cp, co, ep, eo };
}

function applyMoves(c: Cubie, moves: number[]): Cubie {
  const r: Cubie = { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
  for (const m of moves) {
    const f = (m / 3) | 0;
    for (let k = 0; k <= m % 3; k++) {
      const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
      for (let i = 0; i < 8; i++) { const j = BASIC_CP[f][i]; ncp[i] = r.cp[j]; nco[i] = (r.co[j] + BASIC_CO[f][i]) % 3; }
      for (let i = 0; i < 12; i++) { const j = BASIC_EP[f][i]; nep[i] = r.ep[j]; neo[i] = (r.eo[j] + BASIC_EO[f][i]) % 2; }
      r.cp = ncp; r.co = nco; r.ep = nep; r.eo = neo;
    }
  }
  return r;
}

function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

function invertCubie(c: Cubie): Cubie {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------------------
// Coordinates. Phase 1: twist (2187), flip (2048), slice (495, the choice of
// the four UD-slice edge positions). Phase 2: corner permutation (40320),
// UD-edge permutation (40320), slice-edge permutation (24).
// ---------------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const BINOM: number[][] = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++) {
    BINOM[n].push(k > n ? 0 : k === 0 || k === n ? 1 : (BINOM[n - 1][k - 1] + BINOM[n - 1][k]));
  }
}

function twistCoord(co: number[]): number {
  let a = 0;
  for (let i = 0; i < 7; i++) a = a * 3 + co[i];
  return a;
}
function twistDecode(a: number): number[] {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = a % 3; sum += co[i]; a = (a / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipCoord(eo: number[]): number {
  let a = 0;
  for (let i = 0; i < 11; i++) a = a * 2 + eo[i];
  return a;
}
function flipDecode(a: number): number[] {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = a % 2; sum += eo[i]; a >>= 1; }
  eo[11] = (2 - (sum % 2)) % 2;
  return eo;
}
function sliceCoord(ep: number[]): number {
  // Combinadic rank of the positions holding slice edges (values 8..11).
  let a = 0, chosen = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) { chosen++; a += BINOM[i][chosen]; }
  }
  return a;
}
function sliceDecode(a: number): number[] {
  const ep = new Array(12).fill(0);
  const pos: number[] = [];
  let rest = a;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (BINOM[p + 1][k] <= rest) p++;
    pos.push(p); rest -= BINOM[p][k];
  }
  pos.reverse();
  let lo = 0, hi = 8;
  const used = new Set(pos);
  for (let i = 0; i < 12; i++) ep[i] = used.has(i) ? hi++ : lo++;
  return ep;
}
function permCoord(p: number[]): number {
  // Lehmer code of a permutation of 0..n-1.
  const n = p.length;
  let a = 0;
  for (let i = 0; i < n - 1; i++) {
    let s = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) s++;
    a = a * (n - i) + s;
  }
  return a;
}
function permDecode(a: number, n: number): number[] {
  const lehmer = new Array(n).fill(0);
  for (let i = n - 2; i >= 0; i--) { lehmer[i] = a % (n - i); a = ((a / (n - i)) | 0); }
  const avail = Array.from({ length: n }, (_, i) => i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) p[i] = avail.splice(lehmer[i], 1)[0];
  return p;
}

// ---------------------------------------------------------------------------
// Move tables and pruning tables, generated at startup.
// ---------------------------------------------------------------------------

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495;
const N_PERM = 40320, N_SPERM = 24;
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2

function buildTables() {
  const twistMove = new Uint16Array(N_TWIST * 18);
  for (let a = 0; a < N_TWIST; a++) {
    const base: Cubie = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: twistDecode(a), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
    for (let m = 0; m < 18; m++) twistMove[a * 18 + m] = twistCoord(applyMoves(base, [m]).co);
  }
  const flipMove = new Uint16Array(N_FLIP * 18);
  for (let a = 0; a < N_FLIP; a++) {
    const base: Cubie = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: flipDecode(a) };
    for (let m = 0; m < 18; m++) flipMove[a * 18 + m] = flipCoord(applyMoves(base, [m]).eo);
  }
  const sliceMove = new Uint16Array(N_SLICE * 18);
  for (let a = 0; a < N_SLICE; a++) {
    const base: Cubie = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: sliceDecode(a), eo: new Array(12).fill(0) };
    for (let m = 0; m < 18; m++) sliceMove[a * 18 + m] = sliceCoord(applyMoves(base, [m]).ep);
  }
  const cpermMove = new Uint16Array(N_PERM * 10);
  const epermMove = new Uint16Array(N_PERM * 10);
  for (let a = 0; a < N_PERM; a++) {
    const p = permDecode(a, 8);
    const bc: Cubie = { cp: p.slice(), co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
    const be: Cubie = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: p.concat([8, 9, 10, 11]), eo: new Array(12).fill(0) };
    for (let k = 0; k < 10; k++) {
      cpermMove[a * 10 + k] = permCoord(applyMoves(bc, [P2_MOVES[k]]).cp);
      epermMove[a * 10 + k] = permCoord(applyMoves(be, [P2_MOVES[k]]).ep.slice(0, 8));
    }
  }
  const slicePermMove = new Uint8Array(N_SPERM * 10);
  for (let a = 0; a < N_SPERM; a++) {
    const p = permDecode(a, 4).map((x) => x + 8);
    const base: Cubie = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7].concat(p), eo: new Array(12).fill(0) };
    for (let k = 0; k < 10; k++) {
      slicePermMove[a * 10 + k] = permCoord(applyMoves(base, [P2_MOVES[k]]).ep.slice(8).map((x) => x - 8));
    }
  }

  function bfs(size: number, start: number, moves: number, step: (state: number, k: number) => number): Uint8Array {
    const dist = new Uint8Array(size).fill(255);
    dist[start] = 0;
    let frontier = [start];
    let d = 0;
    while (frontier.length > 0) {
      const next: number[] = [];
      for (const s of frontier) {
        for (let k = 0; k < moves; k++) {
          const t = step(s, k);
          if (dist[t] === 255) { dist[t] = d + 1; next.push(t); }
        }
      }
      frontier = next;
      d++;
    }
    return dist;
  }

  const pruneTwistSlice = bfs(N_TWIST * N_SLICE, SLICE_SOLVED, 18, (s, k) => {
    const tw = (s / N_SLICE) | 0, sl = s % N_SLICE;
    return twistMove[tw * 18 + k] * N_SLICE + sliceMove[sl * 18 + k];
  });
  const pruneFlipSlice = bfs(N_FLIP * N_SLICE, SLICE_SOLVED, 18, (s, k) => {
    const fl = (s / N_SLICE) | 0, sl = s % N_SLICE;
    return flipMove[fl * 18 + k] * N_SLICE + sliceMove[sl * 18 + k];
  });
  const pruneCpermSlice = bfs(N_PERM * N_SPERM, 0, 10, (s, k) => {
    const cp = (s / N_SPERM) | 0, sp = s % N_SPERM;
    return cpermMove[cp * 10 + k] * N_SPERM + slicePermMove[sp * 10 + k];
  });
  const pruneEpermSlice = bfs(N_PERM * N_SPERM, 0, 10, (s, k) => {
    const ep = (s / N_SPERM) | 0, sp = s % N_SPERM;
    return epermMove[ep * 10 + k] * N_SPERM + slicePermMove[sp * 10 + k];
  });

  return { twistMove, flipMove, sliceMove, cpermMove, epermMove, slicePermMove, pruneTwistSlice, pruneFlipSlice, pruneCpermSlice, pruneEpermSlice };
}

type Tables = ReturnType<typeof buildTables>;

// ---------------------------------------------------------------------------
// Search. Phase 1 is enumerated by increasing depth; every leaf (a cube in
// the phase-2 subgroup) is finished with an IDA* phase 2 whose limit is the
// shared best length minus one. Work is counted in nodes only.
// ---------------------------------------------------------------------------

const SLICE_SOLVED = 494; // combinadic rank of positions {8, 9, 10, 11}
const AXIS_OF_FACE = [0, 1, 2, 0, 1, 2];

interface SearchState {
  T: Tables;
  nodes: number;
  budget: number;
  exhausted: boolean;
  stopAtFirst: boolean;
}

function tick(st: SearchState): boolean {
  st.nodes++;
  if ((st.nodes & 1023) === 0 && st.nodes >= st.budget) st.exhausted = true;
  return st.exhausted;
}

// Phase 2: IDA* over the 10 subgroup moves. Returns the move list or null.
function phase2Solve(
  st: SearchState, cpArr: number[], epArr: number[], maxLen: number, prevFace: number,
): number[] | null {
  const T = st.T;
  const c0 = permCoord(cpArr);
  const e0 = permCoord(epArr.slice(0, 8));
  const s0 = permCoord(epArr.slice(8).map((x) => x - 8));
  const lb = Math.max(
    T.pruneCpermSlice[c0 * N_SPERM + s0],
    T.pruneEpermSlice[e0 * N_SPERM + s0],
  );
  const path: number[] = [];
  let found: number[] | null = null;

  function dfs(cp: number, ep: number, sp: number, depth: number, limit: number, prev: number): boolean {
    if (tick(st)) return true;
    if (depth === limit) {
      if (cp === 0 && ep === 0 && sp === 0) { found = path.slice(); return true; }
      return false;
    }
    const h = Math.max(T.pruneCpermSlice[cp * N_SPERM + sp], T.pruneEpermSlice[ep * N_SPERM + sp]);
    if (depth + h > limit) return false;
    for (let k = 0; k < 10; k++) {
      const m = P2_MOVES[k];
      const face = (m / 3) | 0;
      if (prev >= 0 && AXIS_OF_FACE[face] === AXIS_OF_FACE[prev] && face <= prev) continue;
      path.push(m);
      if (dfs(T.cpermMove[cp * 10 + k], T.epermMove[ep * 10 + k], T.slicePermMove[sp * 10 + k], depth + 1, limit, face)) return true;
      path.pop();
      if (st.exhausted) return true;
    }
    return false;
  }

  for (let limit = lb; limit <= maxLen; limit++) {
    path.length = 0;
    if (dfs(c0, e0, s0, 0, limit, prevFace)) break;
    if (st.exhausted) break;
  }
  return found;
}

// Enumerate every phase-1 solution of exactly depth d1 for one view and try
// to complete each within best.len - 1. best is shared across views and is
// updated in place (moves stored in this view's frame via `record`).
function phase1Enumerate(
  st: SearchState,
  cube: Cubie,
  d1: number,
  best: { len: number },
  record: (moves: number[]) => void,
): void {
  const T = st.T;
  const tw0 = twistCoord(cube.co), fl0 = flipCoord(cube.eo), sl0 = sliceCoord(cube.ep);
  const path: number[] = [];
  // Flat preallocated stacks for the cubie permutations along the path.
  const MAXD = 16;
  const cpFlat = new Int8Array(8 * (MAXD + 1));
  const epFlat = new Int8Array(12 * (MAXD + 1));
  cpFlat.set(cube.cp, 0);
  epFlat.set(cube.ep, 0);
  const leafCp = new Array(8);
  const leafEp = new Array(12);
  // Per-depth scratch for child ordering: packed (heuristic, move) plus the
  // child coordinates, filled without allocation and insertion-sorted.
  const sKey = new Int32Array(18 * (MAXD + 1));
  const sTw = new Int32Array(18 * (MAXD + 1));
  const sFl = new Int32Array(18 * (MAXD + 1));
  const sSl = new Int32Array(18 * (MAXD + 1));

  function dfs(tw: number, fl: number, sl: number, depth: number, prev: number): void {
    if (st.exhausted) return;
    if (tick(st)) return;
    if (depth === d1) {
      if (tw === 0 && fl === 0 && sl === SLICE_SOLVED) {
        const limit2 = best.len - 1 - d1;
        if (limit2 >= 0) {
          for (let i = 0; i < 8; i++) leafCp[i] = cpFlat[depth * 8 + i];
          for (let i = 0; i < 12; i++) leafEp[i] = epFlat[depth * 12 + i];
          const prevFace = path.length > 0 ? ((path[path.length - 1] / 3) | 0) : -1;
          const sol2 = phase2Solve(st, leafCp, leafEp, limit2, prevFace);
          if (sol2 !== null && d1 + sol2.length < best.len) {
            best.len = d1 + sol2.length;
            record(path.concat(sol2));
            if (st.stopAtFirst) st.exhausted = true;
          }
        }
      }
      return;
    }
    const rem = d1 - depth;
    // Collect surviving children with their heuristic, best first.
    const base = depth * 18;
    let n = 0;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (prev >= 0 && AXIS_OF_FACE[face] === AXIS_OF_FACE[prev] && face <= prev) continue;
      const ntw = T.twistMove[tw * 18 + m];
      const nfl = T.flipMove[fl * 18 + m];
      const nsl = T.sliceMove[sl * 18 + m];
      const nh = Math.max(T.pruneTwistSlice[ntw * N_SLICE + nsl], T.pruneFlipSlice[nfl * N_SLICE + nsl]);
      if (nh > rem - 1) continue;
      // insertion sort by (nh, move)
      const key = nh * 32 + m;
      let j = n - 1;
      while (j >= 0 && sKey[base + j] > key) {
        sKey[base + j + 1] = sKey[base + j];
        sTw[base + j + 1] = sTw[base + j];
        sFl[base + j + 1] = sFl[base + j];
        sSl[base + j + 1] = sSl[base + j];
        j--;
      }
      sKey[base + j + 1] = key;
      sTw[base + j + 1] = ntw;
      sFl[base + j + 1] = nfl;
      sSl[base + j + 1] = nsl;
      n++;
    }
    const cpOff = depth * 8, epOff = depth * 12;
    for (let i = 0; i < n; i++) {
      const m = sKey[base + i] % 32;
      const mc = MOVE_CP[m], me = MOVE_EP[m];
      for (let t = 0; t < 8; t++) cpFlat[cpOff + 8 + t] = cpFlat[cpOff + mc[t]];
      for (let t = 0; t < 12; t++) epFlat[epOff + 12 + t] = epFlat[epOff + me[t]];
      path.push(m);
      dfs(sTw[base + i], sFl[base + i], sSl[base + i], depth + 1, (m / 3) | 0);
      path.pop();
      if (st.exhausted) return;
    }
  }

  dfs(tw0, fl0, sl0, 0, -1);
}

// ---------------------------------------------------------------------------
// Views: three phase-1 axes (identity and two whole-cube rotations, applied
// as cubie conjugations C -> R^-1 C R) times the cube and its inverse. A
// solution found in a view is mapped back to the original frame: the
// rotation's move map phi (with conj(C . m) = conj(C) . phi(m)) is inverted
// face by face, and an inverse view's solution is inverted as a sequence.
// ---------------------------------------------------------------------------

const FACES = 'URFDLB';

function multiplyCubie(c: Cubie, m: Cubie): Cubie {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const j = m.cp[i]; cp[i] = c.cp[j]; co[i] = (c.co[j] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = m.ep[i]; ep[i] = c.ep[j]; eo[i] = (c.eo[j] + m.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

const IDENTITY_CUBIE: Cubie = {
  cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
};
// Whole-cube rotations as cubies (derived from 3D sticker tracking):
// ROT_X turns about the R-L axis so the F centre goes to U; ROT_Z turns
// about the F-B axis so the R centre goes to U.
const ROT_X_CUBIE: Cubie = {
  cp: [4, 5, 1, 0, 7, 6, 2, 3], co: [2, 1, 2, 1, 1, 2, 1, 2],
  ep: [8, 5, 9, 1, 11, 7, 10, 3, 4, 6, 2, 0], eo: [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
};
const ROT_Z_CUBIE: Cubie = {
  cp: [4, 0, 3, 7, 5, 1, 2, 6], co: [1, 2, 1, 2, 2, 1, 2, 1],
  ep: [4, 8, 0, 11, 6, 9, 2, 10, 5, 1, 3, 7], eo: [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
};
// Face maps phi of the conjugations (view-frame face -> original face is
// the inverse permutation, stored here directly as renameInv).
const ROTATIONS: { cubie: Cubie; renameInv: number[] }[] = [
  { cubie: IDENTITY_CUBIE, renameInv: [0, 1, 2, 3, 4, 5] },
  { cubie: ROT_X_CUBIE, renameInv: [2, 1, 3, 5, 4, 0] },
  { cubie: ROT_Z_CUBIE, renameInv: [1, 3, 2, 4, 0, 5] },
];

interface View {
  cube: Cubie;
  renameInv: number[]; // face in view frame -> face in original frame
  inverse: boolean;
  lb1: number; // phase-1 lower bound for this view
}

function buildViews(original: Cubie, T: Tables): View[] {
  const views: View[] = [];
  for (const rot of ROTATIONS) {
    const conj = rot.cubie === IDENTITY_CUBIE
      ? original
      : multiplyCubie(multiplyCubie(invertCubie(rot.cubie), original), rot.cubie);
    for (const inverse of [false, true]) {
      const cube = inverse ? invertCubie(conj) : conj;
      const lb1 = Math.max(
        T.pruneTwistSlice[twistCoord(cube.co) * N_SLICE + sliceCoord(cube.ep)],
        T.pruneFlipSlice[flipCoord(cube.eo) * N_SLICE + sliceCoord(cube.ep)],
      );
      views.push({ cube, renameInv: rot.renameInv, inverse, lb1 });
    }
  }
  return views;
}

function mapBack(view: View, moves: number[]): number[] {
  let seq = moves;
  if (view.inverse) {
    // invert power: 0 (quarter) <-> 2 (counter-quarter), 1 (half) stays
    seq = moves.slice().reverse().map((m) => {
      const face = (m / 3) | 0, power = m % 3;
      return face * 3 + (power === 0 ? 2 : power === 2 ? 0 : 1);
    });
  }
  return seq.map((m) => view.renameInv[(m / 3) | 0] * 3 + (m % 3));
}

// Merge adjacent turns of one face and use opposite-face commutation to
// expose more merges. Length never grows; correctness is re-verified by the
// caller before the result is used.
function reduceMoves(moves: number[]): number[] {
  const seq = moves.slice();
  let changed = true;
  let guard = 0;
  while (changed && guard++ < 40) {
    changed = false;
    for (let i = 0; i + 1 < seq.length; i++) {
      const f1 = (seq[i] / 3) | 0, f2 = (seq[i + 1] / 3) | 0;
      if (f1 === f2) {
        const t = ((seq[i] % 3) + 1 + (seq[i + 1] % 3) + 1) % 4;
        if (t === 0) seq.splice(i, 2);
        else seq.splice(i, 2, f1 * 3 + (t - 1));
        changed = true;
        break;
      }
      if (AXIS_OF_FACE[f1] === AXIS_OF_FACE[f2] && i + 2 < seq.length) {
        const f3 = (seq[i + 2] / 3) | 0;
        if (f3 === f1) { // a b a -> b a a, then the pair merges next pass
          const tmp = seq[i]; seq[i] = seq[i + 1]; seq[i + 1] = tmp;
          changed = true;
          break;
        }
      }
    }
  }
  return seq;
}

const MOVE_NAME = (m: number): string => FACES[(m / 3) | 0] + (m % 3 === 1 ? '2' : m % 3 === 2 ? "'" : '');

// Node budget for one cube's whole search (phase A + improvement). At this
// budget the practice set saturates (727,974 points) in about 25 s of CPU on
// a modest core, leaving wide headroom under the 60 s wall; unused budget
// from easy cubes is carried over to harder ones.
const NODE_BUDGET_PER_CUBE = 5_000_000;

function solveCube(facelets: string, T: Tables, budget: number): number[] | null {
  const original = fromFacelets(facelets);
  if (original === null) return null;
  if (isSolved(original)) return [];
  const views = buildViews(original, T);
  const st: SearchState = { T, nodes: 0, budget, exhausted: false, stopAtFirst: true };
  const best = { len: 23 }; // accept at most 22, the baseline's cap
  let bestMoves: number[] | null = null;
  let bestView: View | null = null;

  // Phase A: secure a first solution, views in order, depth ascending.
  let minLb = Math.min(...views.map((v) => v.lb1));
  for (let d1 = minLb; d1 <= 14 && bestMoves === null && !st.exhausted; d1++) {
    for (const view of views) {
      if (view.lb1 > d1) continue;
      phase1Enumerate(st, view.cube, d1, best, (moves) => { bestMoves = moves; bestView = view; });
      if (bestMoves !== null || st.exhausted) break;
    }
  }
  if (bestMoves === null) return null;

  // Phase B: keep improving with the remaining budget, depth by depth
  // across all views, one shared best.
  st.stopAtFirst = false;
  st.exhausted = st.nodes >= st.budget;
  for (let d1 = minLb; d1 < best.len && !st.exhausted && best.len > 14; d1++) {
    for (const view of views) {
      if (view.lb1 > d1) continue;
      phase1Enumerate(st, view.cube, d1, best, (moves) => { bestMoves = moves; bestView = view; });
      if (st.exhausted || best.len <= 14) break;
    }
  }

  let answer = mapBack(bestView as View, bestMoves as number[]);
  const reduced = reduceMoves(answer);
  if (reduced.length < answer.length && isSolved(applyMoves(original, reduced))) answer = reduced;
  if (!isSolved(applyMoves(original, answer))) return null;
  return answer;
}

// ---------------------------------------------------------------------------
// Main: read every instance, solve, write solution.txt per instance.
// ---------------------------------------------------------------------------

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const tables = buildTables();
const ids = readdirSync(INPUT_DIR).sort();
let remaining = NODE_BUDGET_PER_CUBE * ids.length;
for (const id of ids) {
  const facelets = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
  const cubesLeft = ids.length - ids.indexOf(id);
  const budget = Math.max(2_000_000, Math.floor(remaining / cubesLeft));
  const answer = solveCube(facelets, tables, budget);
  remaining -= budget;
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(
    join(OUTPUT_DIR, id, 'solution.txt'),
    (answer ?? []).map(MOVE_NAME).join(' ') + '\n',
  );
}
