/-
  Goldbach19/Main.lean
  End-to-end equivalence proof for the 19-state 2-symbol blank-tape Turing machine
  `goldbach_19_k14_boot`:
    `stdHalts goldbach19 ↔ ¬ GoldbachConjecture`
  and equivalently
    `stdHalts goldbach19 ↔ ¬ (∀ n : Nat, 4 ≤ n → n % 2 = 0 → GoldbachAt n)`.
-/

import Goldbach19.Outer

namespace Goldbach19

/-! ### 1. Statement of Goldbach's Conjecture (Zero Mathlib) -/

/-- `n` can be written as the sum of two prime numbers. -/
def GoldbachAt (n : Nat) : Prop :=
  ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p + q = n

/-- Goldbach's conjecture: every even integer `2 * w + 4 ≥ 4` is the sum of two primes. -/
def GoldbachConjecture : Prop :=
  ∀ w : Nat, GoldbachAt (2 * w + 4)

/-- Equivalence with the standard `∀ n ≥ 4, n % 2 = 0 → GoldbachAt n` formulation. -/
theorem goldbachConjecture_iff_even :
    GoldbachConjecture ↔ ∀ n : Nat, 4 ≤ n → n % 2 = 0 → GoldbachAt n := by
  constructor
  · intro h n hn heven
    have hw : n = 2 * ((n - 4) / 2) + 4 := by omega
    rw [hw]
    exact h ((n - 4) / 2)
  · intro h w
    exact h (2 * w + 4) (by omega) (by omega)

/-! ### 2. Single-Stage Search Correctness -/

/-- Inductive sweep over candidate pairs `(p, q)` with `p ≥ 1, q ≥ 2`:
    - If there exists a prime pair `(p', q')` with `p' ≤ p` and `p' + q' = p + q`,
      the machine reaches `pairCfg (p + q) 2` in > 0 steps.
    - Otherwise, the machine reaches a halted configuration in > 0 steps. -/
theorem pair_sweep (p : Nat) :
    ∀ (q : Nat), 1 ≤ p → 2 ≤ q →
      ((∃ p' q' : Nat, p' ≤ p ∧ IsPrime p' ∧ IsPrime q' ∧ p' + q' = p + q) →
        ReachesPlus goldbach19 (pairCfg p q) (pairCfg (p + q) 2)) ∧
      ((¬ ∃ p' q' : Nat, p' ≤ p ∧ IsPrime p' ∧ IsPrime q' ∧ p' + q' = p + q) →
        ∃ c, ReachesPlus goldbach19 (pairCfg p q) c ∧ isHalted goldbach19 c) := by
  induction p with
  | zero =>
    intro q hp _
    omega
  | succ p0 ih =>
    intro q _ hq2
    cases p0 with
    | zero =>
      -- p = 1: cannot have a prime `p' ≤ 1`, and `pairCfg 1 q` halts in 2 steps.
      constructor
      · intro ⟨p', _, hle, hp', _, _⟩
        have := hp'.1
        omega
      · intro _
        exact pair_one_halts q
    | succ p1 =>
      -- p = p1 + 2 ≥ 2, q ≥ 2
      have hpc := prime_or_composite (p1 + 2) (by omega)
      have hqc := prime_or_composite q hq2
      constructor
      · intro ⟨p', q', hle, hp', hq', hsum⟩
        rcases hpc with hpP | hpC
        · rcases hqc with hqP | hqC
          · exact pair_both_prime hpP hqP
          · have hstep := pair_p_prime_q_composite hpP hqC
            have hp'_lt : p' ≤ p1 + 1 := Classical.byContradiction fun hgt => by
              have hp'eq : p' = p1 + 2 := by omega
              have hq'eq : q' = q := by omega
              subst hq'eq
              obtain ⟨_, d, hd1, hd2, hdvd⟩ := hqC
              exact hq'.2 d hd1 hd2 hdvd
            have hrec := (ih (q + 1) (by omega) (by omega)).1
              ⟨p', q', hp'_lt, hp', hq', by omega⟩
            have hEq : pairCfg (p1 + 1 + (q + 1)) 2 = pairCfg (p1 + 2 + q) 2 := by
              congr 1; omega
            rw [hEq] at hrec
            simpa [show p1 + 2 - 1 = p1 + 1 by omega] using hstep.trans hrec
        · have hstep := pair_p_composite (q := q) hpC
          have hp'_lt : p' ≤ p1 + 1 := Classical.byContradiction fun hgt => by
            have hp'eq : p' = p1 + 2 := by omega
            subst hp'eq
            obtain ⟨_, d, hd1, hd2, hdvd⟩ := hpC
            exact hp'.2 d hd1 hd2 hdvd
          have hrec := (ih (q + 1) (by omega) (by omega)).1
            ⟨p', q', hp'_lt, hp', hq', by omega⟩
          have hEq : pairCfg (p1 + 1 + (q + 1)) 2 = pairCfg (p1 + 2 + q) 2 := by
            congr 1; omega
          rw [hEq] at hrec
          simpa [show p1 + 2 - 1 = p1 + 1 by omega] using hstep.trans hrec
      · intro hno
        have hstep : ReachesPlus goldbach19 (pairCfg (p1 + 2) q) (pairCfg (p1 + 1) (q + 1)) := by
          rcases hpc with hpP | hpC
          · rcases hqc with hqP | hqC
            · exact absurd ⟨p1 + 2, q, Nat.le_refl _, hpP, hqP, rfl⟩ hno
            · simpa [show p1 + 2 - 1 = p1 + 1 by omega] using pair_p_prime_q_composite hpP hqC
          · simpa [show p1 + 2 - 1 = p1 + 1 by omega] using pair_p_composite (q := q) hpC
        have hno' : ¬ ∃ p' q' : Nat, p' ≤ p1 + 1 ∧ IsPrime p' ∧ IsPrime q' ∧ p' + q' = p1 + 1 + (q + 1) := by
          intro ⟨p', q', hle, hp', hq', hsum⟩
          exact hno ⟨p', q', by omega, hp', hq', by omega⟩
        obtain ⟨c, hreach, hh⟩ := (ih (q + 1) (by omega) (by omega)).2 hno'
        exact ⟨c, hstep.trans hreach, hh⟩

/-- If `2 * w + 4` satisfies Goldbach's conjecture, `stageCfg w` advances to `stageCfg (w + 1)`. -/
theorem stage_advances (w : Nat) (hg : GoldbachAt (2 * w + 4)) :
    ReachesPlus goldbach19 (stageCfg w) (stageCfg (w + 1)) := by
  obtain ⟨p', q', hp', hq', hsum⟩ := hg
  have hle : p' ≤ 2 * w + 2 := by
    have := hq'.1
    omega
  have h := (pair_sweep (2 * w + 2) 2 (by omega) (by omega)).1
    ⟨p', q', hle, hp', hq', by omega⟩
  simpa [stageCfg, show 2 * w + 2 + 2 = 2 * (w + 1) + 2 by omega] using h

/-- If `2 * w + 4` violates Goldbach's conjecture, `stageCfg w` reaches a halted configuration. -/
theorem stage_halts (w : Nat) (hng : ¬ GoldbachAt (2 * w + 4)) :
    ∃ c, ReachesPlus goldbach19 (stageCfg w) c ∧ isHalted goldbach19 c := by
  have hno : ¬ ∃ p' q' : Nat, p' ≤ 2 * w + 2 ∧ IsPrime p' ∧ IsPrime q' ∧ p' + q' = 2 * w + 2 + 2 := by
    intro ⟨p', q', _, hp', hq', hsum⟩
    exact hng ⟨p', q', hp', hq', by omega⟩
  exact (pair_sweep (2 * w + 2) 2 (by omega) (by omega)).2 hno

/-! ### 3. Main Theorems: `stdHalts goldbach19 ↔ ¬ GoldbachConjecture` -/

/-- If `GoldbachConjecture` holds, the machine reaches arbitrarily large step counts from `blankCfg`. -/
private theorem reaches_stage_all (hg : GoldbachConjecture) :
    ∀ w : Nat, ∃ k : Nat, w ≤ k ∧ Steps goldbach19 k blankCfg (stageCfg w) := by
  intro w
  induction w with
  | zero =>
    exact ⟨50, by omega, bootstrap_to_stage0⟩
  | succ w ih =>
    obtain ⟨k, hk, hsteps⟩ := ih
    obtain ⟨d, hd, hadv⟩ := stage_advances w (hg w)
    exact ⟨k + d, by omega, hsteps.trans hadv⟩

/-- If there exists a counterexample `w`, then from `stageCfg 0` the machine reaches
    a halted configuration (by reaching the least counterexample `k ≤ w`). -/
private theorem halts_from_counterexample (w : Nat) :
    ¬ GoldbachAt (2 * w + 4) →
    ∃ c, Reaches goldbach19 (stageCfg 0) c ∧ isHalted goldbach19 c := by
  -- Strong-style helper: either `stageCfg 0` reaches `stageCfg m` or already halts before `m`.
  have hreach : ∀ m : Nat,
      Reaches goldbach19 (stageCfg 0) (stageCfg m) ∨
      (∃ c, Reaches goldbach19 (stageCfg 0) c ∧ isHalted goldbach19 c) := by
    intro m
    induction m with
    | zero => exact Or.inl (Reaches.refl _)
    | succ m ih =>
      rcases ih with hrm | hhalt
      · by_cases hgm : GoldbachAt (2 * m + 4)
        · exact Or.inl (hrm.trans (stage_advances m hgm).toReaches)
        · obtain ⟨c, hc, hh⟩ := stage_halts m hgm
          exact Or.inr ⟨c, hrm.trans hc.toReaches, hh⟩
      · exact Or.inr hhalt
  intro hng
  rcases hreach w with hrw | hhalt
  · obtain ⟨c, hc, hh⟩ := stage_halts w hng
    exact ⟨c, hrw.trans hc.toReaches, hh⟩
  · exact hhalt

/-- Headline Theorem 1: `goldbach_19_k14_boot` halts from the all-zero blank tape
    (under textbook `Int → Bool` semantics) if and only if Goldbach's conjecture is false. -/
theorem goldbach19_halts_iff_not_goldbach :
    stdHalts goldbach19 ↔ ¬ GoldbachConjecture := by
  constructor
  · -- Halts → ¬ GoldbachConjecture
    intro hhalts hg
    have hunb : ∀ m : Nat, ∃ k c, m ≤ k ∧ StdSteps goldbach19 k stdBlank c := by
      intro m
      obtain ⟨k, hk, hsteps⟩ := reaches_stage_all hg m
      obtain ⟨h', hstd⟩ := steps_toStd goldbach19 k 0 blankCfg (stageCfg m) hsteps
      rw [toStd_blank] at hstd
      exact ⟨k, toStd h' (stageCfg m), hk, hstd⟩
    exact not_stdHalts_of_unbounded goldbach19 hunb hhalts
  · -- ¬ GoldbachConjecture → Halts
    intro hngc
    have hex : ∃ w : Nat, ¬ GoldbachAt (2 * w + 4) :=
      Classical.byContradiction fun hall =>
        hngc fun w => Classical.byContradiction fun hnw => hall ⟨w, hnw⟩
    obtain ⟨w, hnw⟩ := hex
    obtain ⟨c, ⟨n, hsteps⟩, hh⟩ := halts_from_counterexample w hnw
    have htotal : Steps goldbach19 (50 + n) blankCfg c := bootstrap_to_stage0.trans hsteps
    obtain ⟨h', hstd⟩ := steps_toStd goldbach19 (50 + n) 0 blankCfg c htotal
    rw [toStd_blank] at hstd
    exact ⟨50 + n, toStd h' c, hstd, halted_toStd goldbach19 h' c hh⟩

/-- Headline Theorem 2: Equivalent formulation using `∀ n ≥ 4, n % 2 = 0 → GoldbachAt n`. -/
theorem goldbach19_halts_iff_goldbach_false :
    stdHalts goldbach19 ↔ ¬ (∀ n : Nat, 4 ≤ n → n % 2 = 0 → GoldbachAt n) := by
  rw [goldbach19_halts_iff_not_goldbach, goldbachConjecture_iff_even]

end Goldbach19
