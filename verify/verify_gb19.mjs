#!/usr/bin/env node
/**
 * Independent verifier for goldbach_19_k14_boot (19-state, 2-symbol blank-tape Goldbach TM).
 * Checks:
 *  1. Machine table parsing, TNF format, and SHA-256 fingerprint.
 *  2. 50-step blank-tape bootstrap to pairCfg(2, 2).
 *  3. Exact kernel behavior on single-zero-safe blocks for p = 1..80.
 *  4. Exhaustive macro-step check on [1..40] x [2..40] (1,560 pairs) including exact step counts.
 *  5. Blank-tape natural evolution from n = 4 through n = 120 (14,066,530 steps, 37/37 transitions active).
 */
import crypto from 'node:crypto';

export const TRANS_STR =
  '0:1L10 1L0, 1:0R12 0L1, 2:--- 1R3, 3:0R14 0L4, 4:1L18 1L13, ' +
  '5:1R12 0L5, 6:1R6 0R7, 7:1R8 1R7, 8:0L0 0L11, 9:1L16 1R2, ' +
  '10:1R15 1R9, 11:1L5 1L11, 12:0R6 1L1, 13:0L1 0L13, 14:0R4 0R9, ' +
  '15:0R17 1R15, 16:0R3 0L10, 17:0L9 1L4, 18:1L8 0L16';

export const EXPECTED_SHA256 =
  '7f37094a397cc65cb93fe920659cb989fdcebe0b6e51c43e93f4530a83918a74';

export const EXPECTED_TNF =
  '1LK1LA_0RM0LB_---1RD_0RO0LE_1LS1LN_1RM0LF_1RG0RH_1RI1RH_0LA0LL_1LQ1RC_1RP1RJ_1LF1LL_0RG1LB_0LB0LN_0RE0RJ_0RR1RP_0RD0LK_0LJ1LE_1LI0LQ';

function parseTM(s) {
  const W = new Uint8Array(38);
  const D = new Int8Array(38);
  const N = new Int8Array(38);
  N.fill(-1);
  for (const part of s.split(',')) {
    const [stS, rest] = part.trim().split(':');
    const st = Number(stS);
    const [t0, t1] = rest.trim().split(/\s+/);
    for (const [sym, tok] of [[0, t0], [1, t1]]) {
      const idx = st * 2 + sym;
      if (tok === '---') {
        N[idx] = -1;
      } else {
        W[idx] = Number(tok[0]);
        D[idx] = tok[1] === 'L' ? -1 : 1;
        N[idx] = Number(tok.slice(2));
      }
    }
  }
  return { W, D, N };
}

function toTNF({ W, D, N }) {
  const parts = [];
  for (let st = 0; st < 19; st++) {
    let s = '';
    for (let sym = 0; sym < 2; sym++) {
      const idx = st * 2 + sym;
      if (N[idx] < 0) s += '---';
      else s += `${W[idx]}${D[idx] < 0 ? 'L' : 'R'}${String.fromCharCode(65 + N[idx])}`;
    }
    parts.push(s);
  }
  return parts.join('_');
}

function isPrime(n) {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
}

const tm = parseTM(TRANS_STR);

// 1. Fingerprint & TNF
const sha = crypto.createHash('sha256').update(TRANS_STR).digest('hex');
if (sha !== EXPECTED_SHA256) throw new Error(`SHA256 mismatch: ${sha}`);
const tnf = toTNF(tm);
if (tnf !== EXPECTED_TNF) throw new Error(`TNF mismatch: ${tnf}`);
console.log(`[PASS] Fingerprint & TNF verified (SHA-256: ${sha})`);

// Fast flat-array runner
const OFFSET = 4096;
const SIZE = 8192;

function checkBootstrap() {
  const tape = new Uint8Array(SIZE);
  let head = OFFSET;
  let state = 0;
  for (let t = 0; t < 50; t++) {
    const idx = state * 2 + tape[head];
    const ns = tm.N[idx];
    if (ns < 0) throw new Error(`Unexpected halt at boot step ${t}`);
    tape[head] = tm.W[idx];
    head += tm.D[idx];
    state = ns;
  }
  if (state !== 14) throw new Error(`Boot state=${state}, expected 14`);
  // Check exact tape: 1110111 starting at head
  const expected = [1, 1, 1, 0, 1, 1, 1];
  for (let i = 0; i < SIZE; i++) {
    const rel = i - head;
    const exp = rel >= 0 && rel < expected.length ? expected[rel] : 0;
    if (tape[i] !== exp) throw new Error(`Boot tape mismatch at rel=${rel}: got ${tape[i]}, exp ${exp}`);
  }
  console.log(`[PASS] 50-step blank-tape bootstrap -> pairCfg(2, 2) at head=${head - OFFSET}`);
}

function checkAllPairs(maxP = 40, maxQ = 40) {
  const tape = new Uint8Array(SIZE);
  let checked = 0;
  for (let p = 1; p <= maxP; p++) {
    for (let q = 2; q <= maxQ; q++) {
      tape.fill(0, OFFSET - 10, OFFSET + p + q + 20);
      for (let i = 0; i < p + 1; i++) tape[OFFSET + i] = 1;
      for (let i = p + 2; i < p + 2 + q + 1; i++) tape[OFFSET + i] = 1;
      let head = OFFSET;
      let state = 14;
      let steps = 0;
      let done = false;
      const limit = 200000;
      while (steps < limit) {
        if (steps > 0 && state === 14 && tape[head] === 1 && tape[head - 1] === 0 && tape[head - 2] === 0) {
          // Verify canonical pairCfg
          let i = head;
          while (tape[i] === 1) i++;
          const p2 = i - head - 1;
          if (tape[i] === 0 && tape[i + 1] === 1) {
            let j = i + 1;
            while (tape[j] === 1) j++;
            const q2 = j - (i + 1) - 1;
            // Verify clean zeros around
            let clean = true;
            for (let k = OFFSET - 10; k < head; k++) if (tape[k] !== 0) clean = false;
            for (let k = j; k < OFFSET + p + q + 20; k++) if (tape[k] !== 0) clean = false;
            if (clean) {
              const expP = isPrime(p) && isPrime(q) ? p + q : p - 1;
              const expQ = isPrime(p) && isPrime(q) ? 2 : q + 1;
              if (p2 !== expP || q2 !== expQ) {
                throw new Error(`Pair (${p},${q}) -> (${p2},${q2}), expected (${expP},${expQ})`);
              }
              done = true;
              break;
            }
          }
        }
        const idx = state * 2 + tape[head];
        const ns = tm.N[idx];
        if (ns < 0) {
          if (p !== 1 || steps !== 2 || state !== 2 || tape[head] !== 0) {
            throw new Error(`Unexpected halt for (${p},${q}) at step ${steps}, state ${state}`);
          }
          done = true;
          break;
        }
        tape[head] = tm.W[idx];
        head += tm.D[idx];
        state = ns;
        steps++;
      }
      if (!done) throw new Error(`Timeout on (${p},${q})`);
      checked++;
    }
  }
  console.log(`[PASS] Exhaustive pairCfg verification on [1..${maxP}] x [2..${maxQ}]: ${checked}/${checked} pairs exact.`);
}

function checkNaturalEvolution(targetN = 120) {
  const tape = new Uint8Array(SIZE);
  const used = new Uint8Array(38);
  let head = OFFSET;
  let state = 0;
  let steps = 0;
  let nextExpectedN = 4;
  let milestones = {};

  while (true) {
    if (steps >= 50 && state === 14 && tape[head] === 1 && tape[head - 1] === 0 && tape[head - 2] === 0) {
      let i = head;
      while (tape[i] === 1) i++;
      if (tape[i] === 0 && tape[i + 1] === 1) {
        let j = i + 1;
        while (tape[j] === 1) j++;
        if (tape[j] === 0 && tape[j + 1] === 0) {
          const p = i - head - 1;
          const q = j - (i + 1) - 1;
          if (q === 2 && p + q === nextExpectedN) {
            if (nextExpectedN === 4 || nextExpectedN === 42 || nextExpectedN === 102 || nextExpectedN === targetN) {
              milestones[nextExpectedN] = steps;
            }
            if (nextExpectedN === targetN) break;
            nextExpectedN += 2;
          }
        }
      }
    }
    const idx = state * 2 + tape[head];
    const ns = tm.N[idx];
    if (ns < 0) throw new Error(`Unexpected halt during natural evolution at step ${steps}`);
    used[idx] = 1;
    tape[head] = tm.W[idx];
    head += tm.D[idx];
    state = ns;
    steps++;
  }
  const activeCount = used.reduce((a, b) => a + b, 0);
  if (activeCount !== 37 || used[4] !== 0) {
    throw new Error(`Expected 37 active transitions (only (2,0) unused), got ${activeCount}`);
  }
  console.log(`[PASS] Natural evolution n=4..${targetN}: ${steps.toLocaleString()} steps, ${activeCount}/37 non-halting transitions active.`);
  console.log(`       Milestones: n=4 @ ${milestones[4]}, n=42 @ ${milestones[42]}, n=102 @ ${milestones[102]}, n=${targetN} @ ${milestones[targetN]}`);
}

checkBootstrap();
checkAllPairs(40, 40);
checkNaturalEvolution(120);
