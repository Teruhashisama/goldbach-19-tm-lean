# Concise Proof of Correctness for `goldbach_19_k14_boot`

This document summarizes the complete mathematical proof that the 19-state, 2-symbol blank-tape Turing machine **`goldbach_19_k14_boot`** halts if and only if Goldbach's conjecture is false. Every definition, invariant, micro-step, and induction below is formally verified in Lean 4.16.0 (`lean4/Goldbach19/`) with zero external dependencies, zero `sorry`, and only standard Lean axioms.

---

## 1. Machine Specification

States are `0..18` (corresponding to `A..S` in TNF), tape symbols are `{0, 1}`, initial state is `0`, initial tape is all `0`s, and the unique halting transition is `(2, 0) = ---`:

```text
0:1L10 1L0, 1:0R12 0L1, 2:--- 1R3, 3:0R14 0L4, 4:1L18 1L13,
5:1R12 0L5, 6:1R6 0R7, 7:1R8 1R7, 8:0L0 0L11, 9:1L16 1R2,
10:1R15 1R9, 11:1L5 1L11, 12:0R6 1L1, 13:0L1 0L13, 14:0R4 0R9,
15:0R17 1R15, 16:0R3 0L10, 17:0L9 1L4, 18:1L8 0L16
```

TNF string (`machine.txt`):

```text
1LK1LA_0RM0LB_---1RD_0RO0LE_1LS1LN_1RM0LF_1RG0RH_1RI1RH_0LA0LL_1LQ1RC_1RP1RJ_1LF1LL_0RG1LB_0LB0LN_0RE0RJ_0RR1RP_0RD0LK_0LJ1LE_1LI0LQ
```

---

## 2. Tape Encoding and Canonical Configurations

We write `L ... [q:c] ... R` for a tape with head in state `q` reading symbol `c`, left context `L`, and right context `R`.

- **Candidate pair `(p, q)`** (`p ≥ 1, q ≥ 2`) is encoded as two unary blocks separated by a single `0`:
  $$\text{pairCfg}(p, q) \;=\; 0^\infty\; [14:1]\; 1^p\; 0\; 1^{q+1}\; 0^\infty.$$
  (Lengths of the two blocks are `p + 1` and `q + 1`.)
- **Stage `w`** (testing even integer `n = 2w + 4`) begins at:
  $$\text{stageCfg}(w) \;=\; \text{pairCfg}(2w + 2,\, 2).$$

### Blank-Tape Bootstrap (50 Steps)

Starting from `0^\infty [0:0] 0^\infty`, direct simulation (`bootstrap_to_stage0` in `Outer.lean`) shows that in **50 steps** the machine reaches:
$$0^\infty\; [14:1]\; 1^2\; 0\; 1^3\; 0^\infty \;=\; \text{pairCfg}(2, 2) \;=\; \text{stageCfg}(0).$$

---

## 3. Single-Zero-Safe 14-State Primality Kernel (`Kernel.lean`)

Consider an arbitrary block of `p + 1` ones flanked by at least one `0` on each side, with arbitrary external tails `L, R`:
$$\text{entryCfg}(p, L, R) \;=\; L\; 0\; [14:1]\; 1^p\; 0\; R.$$

### Case 1: `p = 1`
Two transitions `14(1) → 0R9`, `9(1) → 1R2` reach `L 0 0 1 [2:0] R`, which halts immediately.

### Case 2: `p ≥ 2`
Three transitions `14(1) → 0R9`, `9(1) → 1R2`, `2(1) → 1R3` enter the trial-division checkpoint with `a = 0, b = 2, r = p - 2`:
$$\text{stage3Cfg}(a, b, r, L, R) \;=\; L\; 0\; 1^a\; 0\; 1^b\; [3:\;]\; 1^r\; 0\; R,$$
maintaining `d = a + b`, `b ≥ 2`, `d + r = p`, and `(r = 0 → a = 0)`.

- **Prime exit (`r = 0`, hence `d = p, a = 0`):** One transition `3(0) → 0R14` reaches:
  $$\text{primeExitCfg}(p, L, R) \;=\; L\; 0\; 0\; 1^p\; 0\; [14:\;]\; R.$$
- **Testing divisor `d` (`r = r' + 1`):** Transitions `3(1)→0L4 → 4(1)→1L13 → 13(1)^{b-1} → 13(0)→0L1 → 1(1)^a → 1(0)→0R12` erase the split counter `1^a 0 1^{b-1}` to zeros without ever moving left of the single guard `0`, landing on:
  $$\text{kernelCfg}(u, v, m, q, L, R) \;=\; L\; 0\; 1^u\; [12:0]\; 0^v\; 1^m\; 0\; 1^q\; 0\; R$$
  initially with `u = 0`, `v = d - 1`, `m = 1`, `q = r'`.

### Inner Modulo-Subtraction Loop Invariants
The inner loop preserves:
1. $u + v + 1 = d$,
2. $m = k d + u + 1$ for some $k \in \mathbb{N}$,
3. $d + m + q = p$.

While `q = q' + 1`:
- Each sweep (`12(0) → 6(0)^v → 6(1) → 7(1)^{m-1} → 7(0) → 8(1) → 11(1)^m → 11(0)`) shifts one `1` from the right `1^q` block into `1^m` (`q → q - 1, m → m + 1`).
- If `v = v' + 1`, states `5(1)^{v'+1} → 5(0)→1R12` advance `(u, v'+1) → (u+1, v')` (preserving `k`).
- If `v = 0`, `5(0)→1R12` reads `1` at `12(1)→1L1 → 1(1)^{u+1} → 1(0)→0R12`, wrapping `(d-1, 0) → (0, d-1)` and incrementing `k → k + 1`.

When `q = 0`, we have $p = d + m = (k + 1) d + (u + 1)$ with $1 \le u + 1 \le d$:
- **Divisible (`v = 0`, so `u + 1 = d` and `d ∣ p`):** The return sweep via `8(0)→0L0 → 0(1)^m → 0(0)→1L10` lands on `[10:0]`, and `10(0)→1R15 → 15(1)^{m+1}` restores all `p + 1` ones, exiting at:
  $$\text{compExitCfg}(p, L, R) \;=\; L\; 0\; 1^{p+1}\; [15:0]\; R.$$
- **Not divisible (`v = v' + 1`, so `1 ≤ u + 1 < d` and `d ∤ p`):** The return sweep lands on `[10:1]`, and `10(1)→1R9 → 9(1)→1R2 → 2(1)→1R3` advances to `stage3Cfg(u, v' + 3, m - 1, L, R)` with divisor `u + (v' + 3) = d + 1`. Moreover, if `d + 1 = p`, then `m = 1 = kd + u + 1` forces `u = 0`, ensuring the prime-exit invariant `a = 0`.

By induction on `r = p - d`, the kernel cleanly classifies every `p ≥ 2` without disturbing `L` or `R`:
- `IsPrime p` $\implies$ `entryCfg p L R →⁺ primeExitCfg p L R`,
- `IsComposite p` $\implies$ `entryCfg p L R →⁺ compExitCfg p L R`.

---

## 4. 5-State Unified Outer Controller (`Outer.lean`)

The outer controller (`14..18`) reuses a single **3-step lossless net-left-shift loop** (`16(1)→0L10 → 10(1)→1R9 → 9(0)→1L16`), a **6-step separator hop**, and an **8-step left-boundary bounce** to handle all four outcomes from `pairCfg(p, q)` (`p ≥ 1, q ≥ 2`):

1. **`p = 1`:** Halts in 2 steps at `(2, 0)`.
2. **`p` composite:** Kernel exits at `0^\infty 1^{p+1} [15:0] 1^{q+1} 0^\infty`. Four steps (`15(0)→17(1)→4(0)→18(1)`) shift the separator left by 1 cell to `0^\infty 1^{p-1} [16:1] 0 1^{q+2} 0^\infty`; the 3-step left scan + 8-step left bounce return to `pairCfg(p - 1, q + 1)`.
3. **`p` prime, `q` composite:** Testing `p` yields `0^\infty 1^p 0 [14:1] 1^q 0^\infty = entryCfg(q, 1^p 0^\infty, 0^\infty)`. Testing `q` exits at `0^\infty 1^p 0 1^{q+1} [15:0] 0^\infty`. Three steps (`15(0)→17(0)→9(0)`) append a `1` and enter `[16:1]`; scanning left across `q`, hopping across the separator `0` in 6 steps, scanning left across `p - 1`, and bouncing in 8 steps produce `pairCfg(p - 1, q + 1)`.
4. **`p` prime, `q` prime:** Testing `p` then `q` yields `0^\infty 1^p 0 0 1^q 0 [14:0] 0^\infty`. Four steps (`14(0)→4(0)→18(0)→8(0)`) write `0 1 1` at the right end and enter `0(1)` left-scanning across `1^q`; `0(0)→1L10 → 10(0)→1R15` fill the double zero between `1^p` and `1^q` into `1^{p+q+2}`; `15(1)` scans right to `[15:0] 1 1 0^\infty`; the same 4-step shift + 3-step left scan + 8-step left bounce yield `pairCfg(p + q, 2)`.

---

## 5. End-to-End Equivalence (`Main.lean`)

At stage `w` (testing `n = 2w + 4` from `pairCfg(2w + 2, 2)`), induction on `p` shows:
- If `GoldbachAt (2w + 4)` holds, some prime pair `(p', q')` has `p' ≤ 2w + 2` (since `q' ≥ 2`), so the machine reaches `pairCfg(2w + 4, 2) = stageCfg(w + 1)` in strictly positive steps.
- If `¬ GoldbachAt (2w + 4)`, every pair `(p, q)` with `p ≥ 2` fails primality, so the machine decrements `p` to `1` and halts in `pairCfg(1, 2w + 3)`.

Consequently:
- If Goldbach's conjecture holds, `goldbach19` traverses `stageCfg(0), stageCfg(1), stageCfg(2), ...` forever with strictly increasing step counts; by determinism (`stdSteps_le_of_halted`), it never halts.
- If Goldbach's conjecture is false, `goldbach19` advances to the least counterexample `w` and halts.

Therefore:
$$\text{stdHalts}(\text{goldbach19}) \iff \neg\text{GoldbachConjecture}. \qquad \square$$
