/-
  Goldbach19/Kernel.lean
  Formal verification of the 14-state single-zero-safe primality kernel inside
  `goldbach_19_k14_boot`.

  Given arbitrary external tape tails `L, R : Side` and `p : Nat`, starting from
    `entryCfg p L R := ⟨Q.q14, b0 ▸ₛ L, b1, rep1 p (b0 ▸ₛ R)⟩`
  (visually `... L 0 [14:1] 1^p 0 R ...`, encoding a block of `p + 1` ones):
  - `p = 1`: halts in 2 steps at `(Q.q2, b0)`.
  - `IsPrime p`: reaches `primeExitCfg p L R` (`... L 0 0 1^p 0 [14:] R ...`) in > 0 steps.
  - `IsComposite p`: reaches `compExitCfg p L R` (`... L 0 1^(p+1) [15:0] R ...`) in > 0 steps.
-/

import Goldbach19.TM

namespace Goldbach19

/-- Facing left: `cfgL q l r` places the head on `l 0` with left tail `stail l`. -/
abbrev cfgL (q : Q) (l r : Side) : Cfg := ⟨q, stail l, l 0, r⟩

/-! ### 1. Arithmetic Primality Definitions (Zero Mathlib) -/

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, 2 ≤ d → d < n → ¬ (d ∣ n)

def IsComposite (n : Nat) : Prop :=
  2 ≤ n ∧ ∃ d : Nat, 2 ≤ d ∧ d < n ∧ d ∣ n

theorem prime_or_composite (n : Nat) (hn : 2 ≤ n) : IsPrime n ∨ IsComposite n := by
  by_cases h : ∃ d : Nat, 2 ≤ d ∧ d < n ∧ d ∣ n
  · exact Or.inr ⟨hn, h⟩
  · refine Or.inl ⟨hn, ?_⟩
    intro d hd1 hd2 hdvd
    exact h ⟨d, hd1, hd2, hdvd⟩

/-! ### 2. Single-State Scanning Lemmas -/

theorem scanL_q13_1 (k : Nat) (L R : Side) :
    Reaches goldbach19 (cfgL Q.q13 (rep1 k L) R) (cfgL Q.q13 L (rep0 k R)) := by
  induction k generalizing R with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 (cfgL Q.q13 (b1 ▸ₛ rep1 k L) R) =
              some (cfgL Q.q13 (rep1 k L) (b0 ▸ₛ R)) := rfl
    rw [rep1_succ, rep0_succ_right]
    exact (Reaches.single h1).trans (ih (b0 ▸ₛ R))

theorem scanL_q1_1 (k : Nat) (L R : Side) :
    Reaches goldbach19 (cfgL Q.q1 (rep1 k L) R) (cfgL Q.q1 L (rep0 k R)) := by
  induction k generalizing R with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 (cfgL Q.q1 (b1 ▸ₛ rep1 k L) R) =
              some (cfgL Q.q1 (rep1 k L) (b0 ▸ₛ R)) := rfl
    rw [rep1_succ, rep0_succ_right]
    exact (Reaches.single h1).trans (ih (b0 ▸ₛ R))

theorem scanL_q5_1 (k : Nat) (L R : Side) :
    Reaches goldbach19 (cfgL Q.q5 (rep1 k L) R) (cfgL Q.q5 L (rep0 k R)) := by
  induction k generalizing R with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 (cfgL Q.q5 (b1 ▸ₛ rep1 k L) R) =
              some (cfgL Q.q5 (rep1 k L) (b0 ▸ₛ R)) := rfl
    rw [rep1_succ, rep0_succ_right]
    exact (Reaches.single h1).trans (ih (b0 ▸ₛ R))

theorem scanL_q11_1 (k : Nat) (L R : Side) :
    Reaches goldbach19 (cfgL Q.q11 (rep1 k L) R) (cfgL Q.q11 L (rep1 k R)) := by
  induction k generalizing R with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 (cfgL Q.q11 (b1 ▸ₛ rep1 k L) R) =
              some (cfgL Q.q11 (rep1 k L) (b1 ▸ₛ R)) := rfl
    rw [rep1_succ, rep1_succ_right]
    exact (Reaches.single h1).trans (ih (b1 ▸ₛ R))

theorem scanL_q0_1 (k : Nat) (L R : Side) :
    Reaches goldbach19 (cfgL Q.q0 (rep1 k L) R) (cfgL Q.q0 L (rep1 k R)) := by
  induction k generalizing R with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 (cfgL Q.q0 (b1 ▸ₛ rep1 k L) R) =
              some (cfgL Q.q0 (rep1 k L) (b1 ▸ₛ R)) := rfl
    rw [rep1_succ, rep1_succ_right]
    exact (Reaches.single h1).trans (ih (b1 ▸ₛ R))

theorem scanR_q6_0 (k : Nat) (L R : Side) :
    Reaches goldbach19 (cfgR Q.q6 L (rep0 k R)) (cfgR Q.q6 (rep1 k L) R) := by
  induction k generalizing L with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 (cfgR Q.q6 L (b0 ▸ₛ rep0 k R)) =
              some (cfgR Q.q6 (b1 ▸ₛ L) (rep0 k R)) := rfl
    rw [rep0_succ, rep1_succ_right]
    exact (Reaches.single h1).trans (ih (b1 ▸ₛ L))

theorem scanR_q7_1 (k : Nat) (L R : Side) :
    Reaches goldbach19 (cfgR Q.q7 L (rep1 k R)) (cfgR Q.q7 (rep1 k L) R) := by
  induction k generalizing L with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 (cfgR Q.q7 L (b1 ▸ₛ rep1 k R)) =
              some (cfgR Q.q7 (b1 ▸ₛ L) (rep1 k R)) := rfl
    rw [rep1_succ, rep1_succ_right]
    exact (Reaches.single h1).trans (ih (b1 ▸ₛ L))

theorem scanR_q15_1 (k : Nat) (L R : Side) :
    Reaches goldbach19 (cfgR Q.q15 L (rep1 k R)) (cfgR Q.q15 (rep1 k L) R) := by
  induction k generalizing L with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 (cfgR Q.q15 L (b1 ▸ₛ rep1 k R)) =
              some (cfgR Q.q15 (b1 ▸ₛ L) (rep1 k R)) := rfl
    rw [rep1_succ, rep1_succ_right]
    exact (Reaches.single h1).trans (ih (b1 ▸ₛ L))

/-! ### 3. Canonical Kernel Configurations -/

/-- Entry configuration for testing `p` (block `1^(p+1)`):
    `... L 0 [14:1] 1^p 0 R ...` -/
def entryCfg (p : Nat) (L R : Side) : Cfg :=
  ⟨Q.q14, b0 ▸ₛ L, b1, rep1 p (b0 ▸ₛ R)⟩

/-- Halted configuration reached from `entryCfg 1 L R`:
    `... L 0 0 1 [2:0] R ...` -/
def haltCfg (L R : Side) : Cfg :=
  ⟨Q.q2, b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ L, b0, R⟩

/-- Trial-division checkpoint in state `q3`:
    `... L 0 1^a 0 1^b [3:] 1^r 0 R ...`, where `a + b = d` and `d + r = p`. -/
def stage3Cfg (a b r : Nat) (L R : Side) : Cfg :=
  cfgR Q.q3 (rep1 b (b0 ▸ₛ rep1 a (b0 ▸ₛ L))) (rep1 r (b0 ▸ₛ R))

/-- Inner modulo-subtraction loop configuration in state `q12`:
    `... L 0 1^u [12:0] 0^v 1^m 0 1^q 0 R ...`, where `u + v + 1 = d` and `d + m + q = p`. -/
def kernelCfg (u v m q : Nat) (L R : Side) : Cfg :=
  ⟨Q.q12, rep1 u (b0 ▸ₛ L), b0, rep0 v (rep1 m (b0 ▸ₛ rep1 q (b0 ▸ₛ R)))⟩

/-- Prime exit configuration:
    `... L 0 0 1^p 0 [14:] R ...` -/
def primeExitCfg (p : Nat) (L R : Side) : Cfg :=
  cfgR Q.q14 (b0 ▸ₛ rep1 p (b0 ▸ₛ b0 ▸ₛ L)) R

/-- Composite exit configuration:
    `... L 0 1^(p+1) [15:0] R ...` -/
def compExitCfg (p : Nat) (L R : Side) : Cfg :=
  ⟨Q.q15, rep1 (p + 1) (b0 ▸ₛ L), b0, R⟩

/-! ### 4. Core Kernel Micro-Step Lemmas (L1–L8) -/

/-- L1: `p = 1` halts in exactly 2 steps at `(Q.q2, b0)`. -/
theorem entry_p1_halts (L R : Side) :
    Steps goldbach19 2 (entryCfg 1 L R) (haltCfg L R) ∧ isHalted goldbach19 (haltCfg L R) := by
  constructor
  · have h1 : step goldbach19 (entryCfg 1 L R) =
              some ⟨Q.q9, b0 ▸ₛ b0 ▸ₛ L, b1, b0 ▸ₛ R⟩ := rfl
    have h2 : step goldbach19 ⟨Q.q9, b0 ▸ₛ b0 ▸ₛ L, b1, b0 ▸ₛ R⟩ =
              some (haltCfg L R) := rfl
    exact Steps.step h1 (Steps.step h2 (Steps.refl _))
  · rfl

/-- L2: `p = p' + 2` enters `stage3Cfg 0 2 p' L R` in 3 steps. -/
theorem entry_to_stage3 (p' : Nat) (L R : Side) :
    ReachesPlus goldbach19 (entryCfg (p' + 2) L R) (stage3Cfg 0 2 p' L R) := by
  have h1 : step goldbach19 (entryCfg (p' + 2) L R) =
            some ⟨Q.q9, b0 ▸ₛ b0 ▸ₛ L, b1, b1 ▸ₛ rep1 p' (b0 ▸ₛ R)⟩ := rfl
  have h2 : step goldbach19 ⟨Q.q9, b0 ▸ₛ b0 ▸ₛ L, b1, b1 ▸ₛ rep1 p' (b0 ▸ₛ R)⟩ =
            some ⟨Q.q2, b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ L, b1, rep1 p' (b0 ▸ₛ R)⟩ := rfl
  have h3 : step goldbach19 ⟨Q.q2, b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ L, b1, rep1 p' (b0 ▸ₛ R)⟩ =
            some (stage3Cfg 0 2 p' L R) := rfl
  exact ⟨3, by omega, Steps.step h1 (Steps.step h2 (Steps.step h3 (Steps.refl _)))⟩

/-- L3: When `d = p` (`a = 0, r = 0`), `stage3Cfg 0 p 0 L R` exits as prime in 1 step. -/
theorem stage3_prime_exit (p : Nat) (L R : Side) :
    ReachesPlus goldbach19 (stage3Cfg 0 p 0 L R) (primeExitCfg p L R) := by
  have h1 : step goldbach19 (stage3Cfg 0 p 0 L R) = some (primeExitCfg p L R) := rfl
  exact ReachesPlus.single h1

/-- L4: Entering the modulo inner loop for divisor `d = a + (b + 2)` when `r = r' + 1`. -/
theorem stage3_enter_kernel (a b r' : Nat) (L R : Side) :
    ReachesPlus goldbach19
      (stage3Cfg a (b + 2) (r' + 1) L R)
      (kernelCfg 0 (a + b + 1) 1 r' L R) := by
  -- Step 1: 3(1) -> 0L4
  have h1 : step goldbach19 (stage3Cfg a (b + 2) (r' + 1) L R) =
            some ⟨Q.q4, rep1 (b + 1) (b0 ▸ₛ rep1 a (b0 ▸ₛ L)), b1, b0 ▸ₛ rep1 r' (b0 ▸ₛ R)⟩ := rfl
  -- Step 2: 4(1) -> 1L13
  have h2 : step goldbach19 ⟨Q.q4, rep1 (b + 1) (b0 ▸ₛ rep1 a (b0 ▸ₛ L)), b1, b0 ▸ₛ rep1 r' (b0 ▸ₛ R)⟩ =
            some (cfgL Q.q13 (rep1 (b + 1) (b0 ▸ₛ rep1 a (b0 ▸ₛ L))) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R))) := rfl
  -- Scan 13(1) across (b + 1) ones
  have h3 := scanL_q13_1 (b + 1) (b0 ▸ₛ rep1 a (b0 ▸ₛ L)) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R))
  -- Step 4: 13(0) -> 0L1
  have h4 : step goldbach19 (cfgL Q.q13 (b0 ▸ₛ rep1 a (b0 ▸ₛ L)) (rep0 (b + 1) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R)))) =
            some (cfgL Q.q1 (rep1 a (b0 ▸ₛ L)) (b0 ▸ₛ rep0 (b + 1) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R)))) := rfl
  -- Scan 1(1) across a ones
  have h5 := scanL_q1_1 a (b0 ▸ₛ L) (b0 ▸ₛ rep0 (b + 1) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R)))
  -- Step 6: 1(0) -> 0R12
  have h6' : step goldbach19 (cfgL Q.q1 (b0 ▸ₛ L) (rep0 a (b0 ▸ₛ rep0 (b + 1) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R))))) =
             some (kernelCfg 0 (a + b + 1) 1 r' L R) := by
    have hS : rep0 a (b0 ▸ₛ rep0 (b + 1) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R))) =
              b0 ▸ₛ rep0 (a + b + 1) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R)) := by
      have hA : b0 ▸ₛ rep0 (b + 1) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R)) =
                rep0 (b + 2) (b1 ▸ₛ b0 ▸ₛ rep1 r' (b0 ▸ₛ R)) := rfl
      rw [hA, ← rep0_add, show a + (b + 2) = (a + b + 1) + 1 by omega, rep0_succ]
    rw [hS]
    rfl
  exact (ReachesPlus.single h1).trans_reaches
    ((Reaches.single h2).trans (h3.trans ((Reaches.single h4).trans (h5.trans (Reaches.single h6')))))

/-- Shared right-and-back sweep inside the modulo loop when `q = q' + 1`. -/
private theorem kernel_sweep_q_succ (u v m q' : Nat) (L R : Side) :
    ReachesPlus goldbach19
      (kernelCfg u v (m + 1) (q' + 1) L R)
      (cfgL Q.q5 (rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (rep1 (m + 2) (b0 ▸ₛ rep1 q' (b0 ▸ₛ R)))) := by
  let Rtail := b0 ▸ₛ rep1 q' (b0 ▸ₛ R)
  -- 12(0) -> 0R6
  have h1 : step goldbach19 (kernelCfg u v (m + 1) (q' + 1) L R) =
            some (cfgR Q.q6 (b0 ▸ₛ rep1 u (b0 ▸ₛ L))
              (rep0 v (b1 ▸ₛ rep1 m (b0 ▸ₛ b1 ▸ₛ rep1 q' (b0 ▸ₛ R))))) := rfl
  -- 6(0)^v -> 1^v
  have h2 := scanR_q6_0 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))
              (b1 ▸ₛ rep1 m (b0 ▸ₛ b1 ▸ₛ rep1 q' (b0 ▸ₛ R)))
  -- 6(1) -> 0R7
  have h3 : step goldbach19 (cfgR Q.q6 (rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L)))
              (b1 ▸ₛ rep1 m (b0 ▸ₛ b1 ▸ₛ rep1 q' (b0 ▸ₛ R)))) =
            some (cfgR Q.q7 (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L)))
              (rep1 m (b0 ▸ₛ b1 ▸ₛ rep1 q' (b0 ▸ₛ R)))) := rfl
  -- 7(1)^m
  have h4 := scanR_q7_1 m (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L)))
              (b0 ▸ₛ b1 ▸ₛ rep1 q' (b0 ▸ₛ R))
  -- 7(0) -> 1R8, then 8(1) -> 0L11
  have h5 : step goldbach19 (cfgR Q.q7 (rep1 m (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))))
              (b0 ▸ₛ b1 ▸ₛ rep1 q' (b0 ▸ₛ R))) =
            some ⟨Q.q8, b1 ▸ₛ rep1 m (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))), b1, rep1 q' (b0 ▸ₛ R)⟩ := rfl
  have h6 : step goldbach19 ⟨Q.q8, b1 ▸ₛ rep1 m (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))), b1, rep1 q' (b0 ▸ₛ R)⟩ =
            some (cfgL Q.q11 (rep1 (m + 1) (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L)))) Rtail) := rfl
  -- 11(1)^(m+1)
  have h7 := scanL_q11_1 (m + 1) (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) Rtail
  -- 11(0) -> 1L5
  have h8 : step goldbach19 (cfgL Q.q11 (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (rep1 (m + 1) Rtail)) =
            some (cfgL Q.q5 (rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (rep1 (m + 2) Rtail)) := rfl
  exact (ReachesPlus.single h1).trans_reaches
    (h2.trans ((Reaches.single h3).trans (h4.trans ((Reaches.single h5).trans
      ((Reaches.single h6).trans (h7.trans (Reaches.single h8)))))))

/-- L5: Modulo inner step without wraparound (`v = v' + 1`, `q = q' + 1`). -/
theorem kernel_step_v_succ (u v' m q' : Nat) (L R : Side) :
    ReachesPlus goldbach19
      (kernelCfg u (v' + 1) (m + 1) (q' + 1) L R)
      (kernelCfg (u + 1) v' (m + 2) q' L R) := by
  let Rtail := rep1 (m + 2) (b0 ▸ₛ rep1 q' (b0 ▸ₛ R))
  have h1 := kernel_sweep_q_succ u (v' + 1) m q' L R
  have h2 := scanL_q5_1 (v' + 1) (b0 ▸ₛ rep1 u (b0 ▸ₛ L)) Rtail
  -- 5(0) -> 1R12
  have h3 : step goldbach19 (cfgL Q.q5 (b0 ▸ₛ rep1 u (b0 ▸ₛ L)) (rep0 (v' + 1) Rtail)) =
            some (kernelCfg (u + 1) v' (m + 2) q' L R) := rfl
  exact h1.trans_reaches (h2.trans (Reaches.single h3))

/-- L6: Modulo inner step with wraparound modulo `d = u + 1` (`v = 0`, `q = q' + 1`). -/
theorem kernel_step_v_zero (u m q' : Nat) (L R : Side) :
    ReachesPlus goldbach19
      (kernelCfg u 0 (m + 1) (q' + 1) L R)
      (kernelCfg 0 u (m + 2) q' L R) := by
  let Rtail := b0 ▸ₛ rep1 q' (b0 ▸ₛ R)
  have h1 := kernel_sweep_q_succ u 0 m q' L R
  -- At v = 0: cfgL Q.q5 (b0 ▸ₛ rep1 u (b0 ▸ₛ L)) (rep1 (m + 2) Rtail)
  -- 5(0) -> 1R12
  have h2 : step goldbach19 (cfgL Q.q5 (b0 ▸ₛ rep1 u (b0 ▸ₛ L)) (rep1 (m + 2) Rtail)) =
            some ⟨Q.q12, b1 ▸ₛ rep1 u (b0 ▸ₛ L), b1, rep1 (m + 1) Rtail⟩ := rfl
  -- 12(1) -> 1L1
  have h3 : step goldbach19 ⟨Q.q12, b1 ▸ₛ rep1 u (b0 ▸ₛ L), b1, rep1 (m + 1) Rtail⟩ =
            some (cfgL Q.q1 (rep1 (u + 1) (b0 ▸ₛ L)) (rep1 (m + 2) Rtail)) := rfl
  -- 1(1)^(u+1) -> 0^(u+1)
  have h4 := scanL_q1_1 (u + 1) (b0 ▸ₛ L) (rep1 (m + 2) Rtail)
  -- 1(0) -> 0R12
  have h5 : step goldbach19 (cfgL Q.q1 (b0 ▸ₛ L) (rep0 (u + 1) (rep1 (m + 2) Rtail))) =
            some (kernelCfg 0 u (m + 2) q' L R) := rfl
  exact h1.trans_reaches
    ((Reaches.single h2).trans ((Reaches.single h3).trans (h4.trans (Reaches.single h5))))

/-- Shared finish sweep when `q = 0` (`8(0)` reflects back via `0(1)` to `10`). -/
private theorem kernel_sweep_q_zero (u v m : Nat) (L R : Side) :
    ReachesPlus goldbach19
      (kernelCfg u v (m + 1) 0 L R)
      (cfgL Q.q10 (rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (rep1 (m + 2) (b0 ▸ₛ R))) := by
  -- 12(0) -> 0R6
  have h1 : step goldbach19 (kernelCfg u v (m + 1) 0 L R) =
            some (cfgR Q.q6 (b0 ▸ₛ rep1 u (b0 ▸ₛ L))
              (rep0 v (b1 ▸ₛ rep1 m (b0 ▸ₛ b0 ▸ₛ R)))) := rfl
  -- 6(0)^v
  have h2 := scanR_q6_0 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L)) (b1 ▸ₛ rep1 m (b0 ▸ₛ b0 ▸ₛ R))
  -- 6(1) -> 0R7
  have h3 : step goldbach19 (cfgR Q.q6 (rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (b1 ▸ₛ rep1 m (b0 ▸ₛ b0 ▸ₛ R))) =
            some (cfgR Q.q7 (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (rep1 m (b0 ▸ₛ b0 ▸ₛ R))) := rfl
  -- 7(1)^m
  have h4 := scanR_q7_1 m (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (b0 ▸ₛ b0 ▸ₛ R)
  -- 7(0) -> 1R8, then 8(0) -> 0L0
  have h5 : step goldbach19 (cfgR Q.q7 (rep1 m (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L)))) (b0 ▸ₛ b0 ▸ₛ R)) =
            some ⟨Q.q8, b1 ▸ₛ rep1 m (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))), b0, R⟩ := rfl
  have h6 : step goldbach19 ⟨Q.q8, b1 ▸ₛ rep1 m (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))), b0, R⟩ =
            some (cfgL Q.q0 (rep1 (m + 1) (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L)))) (b0 ▸ₛ R)) := rfl
  -- 0(1)^(m+1)
  have h7 := scanL_q0_1 (m + 1) (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (b0 ▸ₛ R)
  -- 0(0) -> 1L10
  have h8 : step goldbach19 (cfgL Q.q0 (b0 ▸ₛ rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (rep1 (m + 1) (b0 ▸ₛ R))) =
            some (cfgL Q.q10 (rep1 v (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (rep1 (m + 2) (b0 ▸ₛ R))) := rfl
  exact (ReachesPlus.single h1).trans_reaches
    (h2.trans ((Reaches.single h3).trans (h4.trans ((Reaches.single h5).trans
      ((Reaches.single h6).trans (h7.trans (Reaches.single h8)))))))

/-- L7: Divisible exit (`q = 0, v = 0`): restores `1^(p+1)` and exits at `compExitCfg (u + m + 2) L R`. -/
theorem kernel_finish_dvd (u m : Nat) (L R : Side) :
    ReachesPlus goldbach19
      (kernelCfg u 0 (m + 1) 0 L R)
      (compExitCfg (u + m + 2) L R) := by
  have h1 := kernel_sweep_q_zero u 0 m L R
  -- At v = 0: cfgL Q.q10 (b0 ▸ₛ rep1 u (b0 ▸ₛ L)) (rep1 (m + 2) (b0 ▸ₛ R))
  -- 10(0) -> 1R15
  have h2 : step goldbach19 (cfgL Q.q10 (b0 ▸ₛ rep1 u (b0 ▸ₛ L)) (rep1 (m + 2) (b0 ▸ₛ R))) =
            some (cfgR Q.q15 (b1 ▸ₛ rep1 u (b0 ▸ₛ L)) (rep1 (m + 2) (b0 ▸ₛ R))) := rfl
  -- 15(1)^(m+2)
  have h3 := scanR_q15_1 (m + 2) (b1 ▸ₛ rep1 u (b0 ▸ₛ L)) (b0 ▸ₛ R)
  have hEq : cfgR Q.q15 (rep1 (m + 2) (b1 ▸ₛ rep1 u (b0 ▸ₛ L))) (b0 ▸ₛ R) =
             compExitCfg (u + m + 2) L R := by
    unfold cfgR compExitCfg
    simp only [scons_zero, stail_scons]
    congr 1
    have : b1 ▸ₛ rep1 u (b0 ▸ₛ L) = rep1 (u + 1) (b0 ▸ₛ L) := rfl
    rw [this, ← rep1_add, show (m + 2) + (u + 1) = (u + m + 2) + 1 by omega]
  rw [hEq] at h3
  exact h1.trans_reaches ((Reaches.single h2).trans h3)

/-- L8: Non-divisible exit (`q = 0, v = v' + 1`): advances divisor `d → d + 1` into `stage3Cfg u (v' + 3) m L R`. -/
theorem kernel_finish_not_dvd (u v' m : Nat) (L R : Side) :
    ReachesPlus goldbach19
      (kernelCfg u (v' + 1) (m + 1) 0 L R)
      (stage3Cfg u (v' + 3) m L R) := by
  have h1 := kernel_sweep_q_zero u (v' + 1) m L R
  -- cfgL Q.q10 (b1 ▸ₛ rep1 v' (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (b1 ▸ₛ b1 ▸ₛ rep1 m (b0 ▸ₛ R))
  -- 3 steps: 10(1)->1R9, 9(1)->1R2, 2(1)->1R3
  have h2 : step goldbach19
              (cfgL Q.q10 (rep1 (v' + 1) (b0 ▸ₛ rep1 u (b0 ▸ₛ L))) (rep1 (m + 2) (b0 ▸ₛ R))) =
            some ⟨Q.q9, b1 ▸ₛ rep1 v' (b0 ▸ₛ rep1 u (b0 ▸ₛ L)), b1, b1 ▸ₛ rep1 m (b0 ▸ₛ R)⟩ := rfl
  have h3 : step goldbach19 ⟨Q.q9, b1 ▸ₛ rep1 v' (b0 ▸ₛ rep1 u (b0 ▸ₛ L)), b1, b1 ▸ₛ rep1 m (b0 ▸ₛ R)⟩ =
            some ⟨Q.q2, b1 ▸ₛ b1 ▸ₛ rep1 v' (b0 ▸ₛ rep1 u (b0 ▸ₛ L)), b1, rep1 m (b0 ▸ₛ R)⟩ := rfl
  have h4 : step goldbach19 ⟨Q.q2, b1 ▸ₛ b1 ▸ₛ rep1 v' (b0 ▸ₛ rep1 u (b0 ▸ₛ L)), b1, rep1 m (b0 ▸ₛ R)⟩ =
            some (stage3Cfg u (v' + 3) m L R) := rfl
  exact h1.trans_reaches
    ((Reaches.single h2).trans ((Reaches.single h3).trans (Reaches.single h4)))

/-! ### 5. Inductive Correctness of the Modulo Loop and Trial-Division Loop -/

private theorem not_dvd_of_rem {d k r : Nat} (hr1 : 0 < r) (hr2 : r < d) :
    ¬ (d ∣ k * d + r) := by
  intro ⟨q, hq⟩
  -- k * d + r = d * q
  have hlt1 : k < q := Classical.byContradiction fun hle => by
    have h1 : q ≤ k := Nat.le_of_not_lt hle
    have h2 : d * q ≤ d * k := Nat.mul_le_mul_left d h1
    rw [Nat.mul_comm d k] at h2
    omega
  have hge : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hlt1
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k] at hge
  omega

/-- Inductive correctness of the inner modulo loop for fixed divisor `d` and dividend `p`. -/
theorem kernel_loop (q : Nat) :
    ∀ (u v m k d p : Nat) (L R : Side),
      u + v + 1 = d →
      m + 1 = k * d + u + 1 →
      d + (m + 1) + q = p →
      (d ∣ p → ReachesPlus goldbach19 (kernelCfg u v (m + 1) q L R) (compExitCfg p L R)) ∧
      (¬ (d ∣ p) →
        ∃ a b : Nat, a + b = d + 1 ∧ 2 ≤ b ∧ (d + 1 = p → a = 0) ∧
          ReachesPlus goldbach19 (kernelCfg u v (m + 1) q L R) (stage3Cfg a b (p - (d + 1)) L R)) := by
  induction q with
  | zero =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      -- v = 0 => u + 1 = d, so p = d + (k * d + d) = (k + 2) * d, hence d ∣ p.
      have hp : p = u + m + 2 := by omega
      have hdvd : d ∣ p := by
        refine ⟨k + 2, ?_⟩
        have : p = d * (k + 2) := by
          rw [Nat.mul_add, Nat.mul_comm d k]
          omega
        exact this
      constructor
      · intro _
        rw [hp]
        exact kernel_finish_dvd u m L R
      · intro hndvd
        exact absurd hdvd hndvd
    | succ v' =>
      -- v = v' + 1 => 1 ≤ u + 1 < d, so p = (k + 1) * d + (u + 1), hence ¬ (d ∣ p).
      have hndvd : ¬ (d ∣ p) := by
        have hpEq : p = (k + 1) * d + (u + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hpEq]
        exact not_dvd_of_rem (by omega) (by omega)
      constructor
      · intro hdvd
        exact absurd hdvd hndvd
      · intro _
        refine ⟨u, v' + 3, by omega, by omega, ?_, ?_⟩
        · intro hdp
          -- If d + 1 = p, then m = 0, so k * d + u = 0, hence u = 0.
          have hkm : k * d + u = 0 := by omega
          omega
        · have hmEq : p - (d + 1) = m := by omega
          rw [hmEq]
          exact kernel_finish_not_dvd u v' m L R
  | succ q' ih =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      -- Wraparound step: (u, 0, m+1, q'+1) -> (0, u, m+2, q')
      have hstep := kernel_step_v_zero u m q' L R
      have hrec := ih 0 u (m + 1) (k + 1) d p L R (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) (by omega)
      constructor
      · intro hdvd
        exact hstep.trans (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, hstep.trans hreach⟩
    | succ v' =>
      -- Non-wraparound step: (u, v'+1, m+1, q'+1) -> (u+1, v', m+2, q')
      have hstep := kernel_step_v_succ u v' m q' L R
      have hrec := ih (u + 1) v' (m + 1) k d p L R (by omega) (by omega) (by omega)
      constructor
      · intro hdvd
        exact hstep.trans (hrec.1 hdvd)
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, hstep.trans hreach⟩

/-- Inductive correctness of the outer trial-division loop from divisor `d` up to `p`. -/
theorem stage3_loop (r : Nat) :
    ∀ (a b d p : Nat) (L R : Side),
      a + b = d →
      2 ≤ b →
      d + r = p →
      (r = 0 → a = 0) →
      ((∃ d' : Nat, d ≤ d' ∧ d' < p ∧ d' ∣ p) →
        ReachesPlus goldbach19 (stage3Cfg a b r L R) (compExitCfg p L R)) ∧
      ((∀ d' : Nat, d ≤ d' → d' < p → ¬ (d' ∣ p)) →
        ReachesPlus goldbach19 (stage3Cfg a b r L R) (primeExitCfg p L R)) := by
  induction r with
  | zero =>
    intro a b d p L R hab hb hsum hzero
    have ha : a = 0 := hzero rfl
    have hbp : b = p := by omega
    constructor
    · intro ⟨d', hd1, hd2, _⟩
      omega
    · intro _
      rw [ha, hbp]
      exact stage3_prime_exit p L R
  | succ r' ih =>
    intro a b d p L R hab hb hsum _
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have henter := stage3_enter_kernel a b' r' L R
    have hker := kernel_loop r' 0 (a + b' + 1) 0 0 d p L R (by omega) (by omega) (by omega)
    constructor
    · intro ⟨d', hd1, hd2, hdvd'⟩
      by_cases hd : d ∣ p
      · exact henter.trans (hker.1 hd)
      · obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hd
        have hrEq : p - (d + 1) = r' := by omega
        rw [hrEq] at hnext
        have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
        have hd'_gt : d + 1 ≤ d' := Classical.byContradiction fun hlt => by
          have heq : d' = d := by omega
          subst heq
          exact hd hdvd'
        exact henter.trans (hnext.trans (hrec.1 ⟨d', hd'_gt, hd2, hdvd'⟩))
    · intro hnodiv
      have hnd : ¬ (d ∣ p) := hnodiv d (Nat.le_refl d) (by omega)
      obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hnd
      have hrEq : p - (d + 1) = r' := by omega
      rw [hrEq] at hnext
      have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
      have hnodiv' : ∀ d' : Nat, d + 1 ≤ d' → d' < p → ¬ (d' ∣ p) := by
        intro d' h1 h2
        exact hnodiv d' (by omega) h2
      exact henter.trans (hnext.trans (hrec.2 hnodiv'))

/-! ### 6. Final Black-Box Primality Kernel Theorems -/

/-- Black-box prime behavior: `IsPrime p → entryCfg p L R →⁺ primeExitCfg p L R`. -/
theorem kernel_prime {p : Nat} (hp : IsPrime p) (L R : Side) :
    ReachesPlus goldbach19 (entryCfg p L R) (primeExitCfg p L R) := by
  obtain ⟨hp2, hnodiv⟩ := hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).2 hnodiv
  exact h1.trans h2

/-- Black-box composite behavior: `IsComposite p → entryCfg p L R →⁺ compExitCfg p L R`. -/
theorem kernel_composite {p : Nat} (hp : IsComposite p) (L R : Side) :
    ReachesPlus goldbach19 (entryCfg p L R) (compExitCfg p L R) := by
  obtain ⟨hp2, hex⟩ := hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := entry_to_stage3 p' L R
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) L R rfl (by omega) (by omega) (fun _ => rfl)).1 hex
  exact h1.trans h2

end Goldbach19
