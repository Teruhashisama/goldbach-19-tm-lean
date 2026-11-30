/-
  Goldbach19/Outer.lean
  Formal verification of the 5-state unified outer controller (`q14..q18`) and
  50-step blank-tape bootstrap of `goldbach_19_k14_boot`.

  Canonical pair configuration:
    `pairCfg p q := entryCfg p const0 (rep1 (q + 1) const0)`
  (visually `... 00 [14:1] 1^p 0 1^(q+1) 00 ...`, representing candidate pair `(p, q)`).

  Macro transitions proved here:
  - `bootstrap_to_stage0`: `blankCfg →⁵⁰ pairCfg 2 2`
  - `pair_one_halts`: `pairCfg 1 q →² haltCfg` (halted at `(Q.q2, b0)`)
  - `pair_p_composite`: `IsComposite p → pairCfg p q →⁺ pairCfg (p - 1) (q + 1)`
  - `pair_p_prime_q_composite`: `IsPrime p → IsComposite q → pairCfg p q →⁺ pairCfg (p - 1) (q + 1)`
  - `pair_both_prime`: `IsPrime p → IsPrime q → pairCfg p q →⁺ pairCfg (p + q) 2`
-/

import Goldbach19.Kernel

namespace Goldbach19

/-! ### 1. Canonical Pair & Stage Configurations -/

/-- Canonical candidate-pair configuration `(p, q)`:
    `... 00 [14:1] 1^p 0 1^(q+1) 00 ...` (blocks `1^(p+1) 0 1^(q+1)`). -/
def pairCfg (p q : Nat) : Cfg :=
  entryCfg p const0 (rep1 (q + 1) const0)

/-- Stage `w` starts testing even integer `n = 2 * w + 4` at pair `(2 * w + 2, 2)`. -/
def stageCfg (w : Nat) : Cfg :=
  pairCfg (2 * w + 2) 2

/-! ### 2. 50-Step Blank-Tape Bootstrap (`winRun_sound`) -/

private def bootWinStart : WinCfg :=
  { state := Q.q0
    left  := List.replicate 8 b0
    cur   := b0
    right := List.replicate 8 b0 }

private def bootWinEnd : WinCfg :=
  { state := Q.q14
    left  := List.replicate 6 b0
    cur   := b1
    right := [b1, b1, b0, b1, b1, b1, b0, b0, b0, b0] }

private theorem boot_win_check : winRun goldbach19 50 bootWinStart = some bootWinEnd := by
  rfl

/-- Starting from the all-zero blank tape in state `0`, `goldbach19` reaches
    `stageCfg 0 = pairCfg 2 2` (`1110111` for `n = 4`) in exactly 50 steps. -/
theorem bootstrap_to_stage0 : Steps goldbach19 50 blankCfg (stageCfg 0) := by
  have h := winRun_sound goldbach19 50 bootWinStart bootWinEnd boot_win_check const0 const0
  have hL : (⟨bootWinStart.state, bootWinStart.left ++ₛ const0, bootWinStart.cur,
              bootWinStart.right ++ₛ const0⟩ : Cfg) = blankCfg := by
    unfold bootWinStart blankCfg
    have h8 : List.replicate 8 b0 ++ₛ const0 = const0 := by
      have : List.replicate 8 b0 ++ₛ const0 = rep0 8 const0 := rfl
      rw [this, rep0_const0]
    rw [h8]
  have hR : (⟨bootWinEnd.state, bootWinEnd.left ++ₛ const0, bootWinEnd.cur,
              bootWinEnd.right ++ₛ const0⟩ : Cfg) = stageCfg 0 := by
    unfold bootWinEnd stageCfg pairCfg entryCfg
    have h6 : List.replicate 6 b0 ++ₛ const0 = b0 ▸ₛ const0 := by
      have : List.replicate 6 b0 ++ₛ const0 = rep0 6 const0 := rfl
      rw [this, rep0_const0, ← const0_unfold]
    have hRtail : [b1, b1, b0, b1, b1, b1, b0, b0, b0, b0] ++ₛ const0 =
                  rep1 2 (b0 ▸ₛ rep1 3 const0) := by
      simp only [sapp, rep1, srep]
      rw [← const0_unfold, ← const0_unfold, ← const0_unfold, ← const0_unfold]
    rw [h6, hRtail]
  rw [hL, hR] at h
  exact h

/-! ### 3. Unified Outer Scanning & Boundary Gadgets -/

/-- 3-step lossless net-left-shift loop across `k` ones:
    `16(1)->0L10 -> 10(1)->1R9 -> 9(0)->1L16`. -/
theorem left_scan_16 (k : Nat) (L R : Side) :
    Reaches goldbach19
      ⟨Q.q16, rep1 k L, b1, R⟩
      ⟨Q.q16, L, b1, rep1 k R⟩ := by
  induction k generalizing R with
  | zero => exact Reaches.refl _
  | succ k ih =>
    have h1 : step goldbach19 ⟨Q.q16, b1 ▸ₛ rep1 k L, b1, R⟩ =
              some ⟨Q.q10, rep1 k L, b1, b0 ▸ₛ R⟩ := rfl
    have h2 : step goldbach19 ⟨Q.q10, rep1 k L, b1, b0 ▸ₛ R⟩ =
              some ⟨Q.q9, b1 ▸ₛ rep1 k L, b0, R⟩ := rfl
    have h3 : step goldbach19 ⟨Q.q9, b1 ▸ₛ rep1 k L, b0, R⟩ =
              some ⟨Q.q16, rep1 k L, b1, b1 ▸ₛ R⟩ := rfl
    rw [rep1_succ, rep1_succ_right]
    exact (Reaches.single h1).trans ((Reaches.single h2).trans ((Reaches.single h3).trans (ih (b1 ▸ₛ R))))

private def bounceWinStart : WinCfg :=
  { state := Q.q16, left := [b0, b0], cur := b1, right := [b1] }

private def bounceWinEnd : WinCfg :=
  { state := Q.q14, left := [b0, b0], cur := b1, right := [b1] }

private theorem bounce_win_check : winRun goldbach19 8 bounceWinStart = some bounceWinEnd := by
  rfl

/-- 8-step automatic left-boundary bounce:
    `... 00 [16:1] 1 R' →⁸ ... 00 [14:1] 1 R'`. -/
theorem left_bounce_16 (R' : Side) :
    ReachesPlus goldbach19
      ⟨Q.q16, const0, b1, b1 ▸ₛ R'⟩
      ⟨Q.q14, const0, b1, b1 ▸ₛ R'⟩ := by
  have h := winRun_reachesPlus goldbach19 8 (by omega) bounceWinStart bounceWinEnd bounce_win_check const0 R'
  have hc : [b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp]
    rw [← const0_unfold, ← const0_unfold]
  simpa [bounceWinStart, bounceWinEnd, hc] using h

private def hopWinStart : WinCfg :=
  { state := Q.q16, left := [b0, b1], cur := b1, right := [b1] }

private def hopWinEnd : WinCfg :=
  { state := Q.q16, left := [], cur := b1, right := [b0, b1, b1] }

private theorem hop_win_check : winRun goldbach19 6 hopWinStart = some hopWinEnd := by
  rfl

/-- 6-step zero-separator hop from right block back to left block:
    `... L 1 0 [16:1] 1 R' →⁶ ... L [16:1] 0 1 1 R'`. -/
theorem zero_hop_16 (L R' : Side) :
    ReachesPlus goldbach19
      ⟨Q.q16, b0 ▸ₛ b1 ▸ₛ L, b1, b1 ▸ₛ R'⟩
      ⟨Q.q16, L, b1, b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R'⟩ := by
  simpa [hopWinStart, hopWinEnd] using
    winRun_reachesPlus goldbach19 6 (by omega) hopWinStart hopWinEnd hop_win_check L R'

private def shift15WinStart : WinCfg :=
  { state := Q.q15, left := [b1, b1], cur := b0, right := [b1] }

private def shift15WinEnd : WinCfg :=
  { state := Q.q16, left := [], cur := b1, right := [b0, b1, b1] }

private theorem shift15_win_check : winRun goldbach19 4 shift15WinStart = some shift15WinEnd := by
  rfl

/-- 4-step separator shift after `15(0)` with `1` on the right (`15(0)->17(1)->4(0)->18(1)->16(1)`):
    `... L 1 1 [15:0] 1 R' →⁴ ... L [16:1] 0 1 1 R'`. -/
theorem shift_15_one (L R' : Side) :
    ReachesPlus goldbach19
      ⟨Q.q15, b1 ▸ₛ b1 ▸ₛ L, b0, b1 ▸ₛ R'⟩
      ⟨Q.q16, L, b1, b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R'⟩ := by
  simpa [shift15WinStart, shift15WinEnd] using
    winRun_reachesPlus goldbach19 4 (by omega) shift15WinStart shift15WinEnd shift15_win_check L R'

private def turn15WinStart : WinCfg :=
  { state := Q.q15, left := [b1], cur := b0, right := [b0] }

private def turn15WinEnd : WinCfg :=
  { state := Q.q16, left := [], cur := b1, right := [b1, b0] }

private theorem turn15_win_check : winRun goldbach19 3 turn15WinStart = some turn15WinEnd := by
  rfl

/-- 3-step right-end turnaround after `15(0)` with `0` on the right (`15(0)->17(0)->9(0)->16(1)`):
    `... L 1 [15:0] 0 R' →³ ... L [16:1] 1 0 R'`. -/
theorem turn_15_zero (L R' : Side) :
    ReachesPlus goldbach19
      ⟨Q.q15, b1 ▸ₛ L, b0, b0 ▸ₛ R'⟩
      ⟨Q.q16, L, b1, b1 ▸ₛ b0 ▸ₛ R'⟩ := by
  simpa [turn15WinStart, turn15WinEnd] using
    winRun_reachesPlus goldbach19 3 (by omega) turn15WinStart turn15WinEnd turn15_win_check L R'

private def mergeStartWin : WinCfg :=
  { state := Q.q14, left := [b0, b1], cur := b0, right := [b0] }

private def mergeEndWin : WinCfg :=
  { state := Q.q0, left := [], cur := b1, right := [b0, b1, b1] }

private theorem merge_win_check : winRun goldbach19 4 mergeStartWin = some mergeEndWin := by
  rfl

/-- 4-step turnaround at right end after both `p` and `q` pass primality:
    `... L 1 0 [14:0] 0 R' →⁴ ... L [0:1] 0 1 1 R'`. -/
theorem merge_turn_14 (L R' : Side) :
    ReachesPlus goldbach19
      ⟨Q.q14, b0 ▸ₛ b1 ▸ₛ L, b0, b0 ▸ₛ R'⟩
      ⟨Q.q0, L, b1, b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R'⟩ := by
  simpa [mergeStartWin, mergeEndWin] using
    winRun_reachesPlus goldbach19 4 (by omega) mergeStartWin mergeEndWin merge_win_check L R'

/-! ### 4. The Four Outer Macro-Transition Theorems -/

/-- Macro 1: `pairCfg 1 q` halts in 2 steps at `(Q.q2, b0)`. -/
theorem pair_one_halts (q : Nat) :
    ∃ c, ReachesPlus goldbach19 (pairCfg 1 q) c ∧ isHalted goldbach19 c := by
  obtain ⟨hs, hh⟩ := entry_p1_halts const0 (rep1 (q + 1) const0)
  exact ⟨haltCfg const0 (rep1 (q + 1) const0), ⟨2, by omega, hs⟩, hh⟩

/-- Macro 2: Left block `p` is composite (`p ≥ 4`) → `pairCfg (p - 1) (q + 1)`. -/
theorem pair_p_composite {p q : Nat} (hp : IsComposite p) :
    ReachesPlus goldbach19 (pairCfg p q) (pairCfg (p - 1) (q + 1)) := by
  have hp2 : 2 ≤ p := hp.1
  -- Kernel exits composite at `compExitCfg p const0 (rep1 (q + 1) const0)`
  have h1 := kernel_composite hp const0 (rep1 (q + 1) const0)
  -- Since `p ≥ 2`, `p + 1 = (p - 1) + 2`, so left has at least two `1`s.
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  -- `compExitCfg (p'+2) const0 (rep1 (q+1) const0) = ⟨Q.q15, b1 ▸ₛ b1 ▸ₛ rep1 (p'+1) (b0 ▸ₛ const0), b0, b1 ▸ₛ rep1 q const0⟩`
  have h2 := shift_15_one (rep1 (p' + 1) (b0 ▸ₛ const0)) (rep1 q const0)
  -- 3-step left scan across `p' + 1` ones
  have h3 := left_scan_16 (p' + 1) (b0 ▸ₛ const0) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ rep1 q const0)
  -- 8-step left-boundary bounce (right starts with `b1` since `p' + 1 ≥ 1`)
  have h4 := left_bounce_16 (rep1 p' (b0 ▸ₛ rep1 (q + 2) const0))
  -- Normalize `b0 ▸ₛ const0 = const0`
  have hc : b0 ▸ₛ const0 = const0 := const0_unfold.symm
  have h3' : Reaches goldbach19
      ⟨Q.q16, rep1 (p' + 1) (b0 ▸ₛ const0), b1, b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ rep1 q const0⟩
      ⟨Q.q16, const0, b1, b1 ▸ₛ rep1 p' (b0 ▸ₛ rep1 (q + 2) const0)⟩ := by
    simpa [hc, rep1_succ] using h3
  have hEnd : (⟨Q.q14, const0, b1, b1 ▸ₛ rep1 p' (b0 ▸ₛ rep1 (q + 2) const0)⟩ : Cfg) =
              pairCfg (p' + 2 - 1) (q + 1) := by
    unfold pairCfg entryCfg
    rw [hc]
    simp only [show p' + 2 - 1 = p' + 1 by omega, rep1_succ]
  rw [hEnd] at h4
  exact h1.trans (h2.trans_reaches (h3'.trans h4.toReaches))

/-- Helper: when `p` is prime, testing `p` in `pairCfg p q` lands cleanly on `entryCfg q (rep1 p const0) const0`. -/
private theorem pair_p_prime_to_q {p q : Nat} (hp : IsPrime p) :
    ReachesPlus goldbach19 (pairCfg p q) (entryCfg q (rep1 p const0) const0) := by
  have h1 := kernel_prime hp const0 (rep1 (q + 1) const0)
  have hEq : primeExitCfg p const0 (rep1 (q + 1) const0) =
             entryCfg q (rep1 p const0) const0 := by
    unfold primeExitCfg cfgR entryCfg
    have hc : b0 ▸ₛ const0 = const0 := const0_unfold.symm
    simp only [rep1_succ, scons_zero, stail_scons, hc]
  rw [hEq] at h1
  exact h1

/-- Macro 3: Left block `p` is prime and right block `q` is composite → `pairCfg (p - 1) (q + 1)`. -/
theorem pair_p_prime_q_composite {p q : Nat} (hp : IsPrime p) (hq : IsComposite q) :
    ReachesPlus goldbach19 (pairCfg p q) (pairCfg (p - 1) (q + 1)) := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  have h1 := pair_p_prime_to_q (q := q' + 2) hp
  have h2 := kernel_composite hq (rep1 (p' + 2) const0) const0
  -- compExitCfg (q'+2) (rep1 (p'+2) const0) const0
  -- = ⟨Q.q15, b1 ▸ₛ rep1 (q'+2) (b0 ▸ₛ rep1 (p'+2) const0), b0, b0 ▸ₛ const0⟩
  have h3 := turn_15_zero (rep1 (q' + 2) (b0 ▸ₛ rep1 (p' + 2) const0)) const0
  have h3' : ReachesPlus goldbach19
      (compExitCfg (q' + 2) (rep1 (p' + 2) const0) const0)
      ⟨Q.q16, rep1 (q' + 2) (b0 ▸ₛ rep1 (p' + 2) const0), b1, b1 ▸ₛ const0⟩ := by
    unfold compExitCfg
    have hc : b0 ▸ₛ const0 = const0 := const0_unfold.symm
    simpa [rep1_succ, hc] using h3
  -- Left scan across q'+2 ones
  have h4 := left_scan_16 (q' + 2) (b0 ▸ₛ rep1 (p' + 2) const0) (b1 ▸ₛ const0)
  -- Zero hop across separator: `rep1 (p'+2) const0 = b1 ▸ₛ rep1 (p'+1) const0`,
  -- `rep1 (q'+2) (b1 ▸ₛ const0) = b1 ▸ₛ rep1 (q'+1) (b1 ▸ₛ const0)`
  have h5 := zero_hop_16 (rep1 (p' + 1) const0) (rep1 (q' + 1) (b1 ▸ₛ const0))
  -- Left scan across p'+1 ones
  have h6 := left_scan_16 (p' + 1) const0 (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ rep1 (q' + 1) (b1 ▸ₛ const0))
  -- Left bounce (since p'+1 ≥ 1)
  have h7 := left_bounce_16 (rep1 p' (b0 ▸ₛ rep1 (q' + 4) const0))
  -- Align the right tail `b1 ▸ₛ b1 ▸ₛ rep1 (q'+1) (b1 ▸ₛ const0) = rep1 (q'+4) const0`
  have hRtail : b1 ▸ₛ b1 ▸ₛ rep1 (q' + 1) (b1 ▸ₛ const0) = rep1 (q' + 4) const0 := by
    rw [← rep1_succ_right]
    rfl
  have h6' : Reaches goldbach19
      ⟨Q.q16, rep1 (p' + 1) const0, b1, b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ rep1 (q' + 1) (b1 ▸ₛ const0)⟩
      ⟨Q.q16, const0, b1, b1 ▸ₛ rep1 p' (b0 ▸ₛ rep1 (q' + 4) const0)⟩ := by
    rw [hRtail]
    rw [hRtail] at h6
    simpa [rep1_succ] using h6
  have hEnd : (⟨Q.q14, const0, b1, b1 ▸ₛ rep1 p' (b0 ▸ₛ rep1 (q' + 4) const0)⟩ : Cfg) =
              pairCfg (p' + 2 - 1) (q' + 2 + 1) := by
    unfold pairCfg entryCfg
    have hc : b0 ▸ₛ const0 = const0 := const0_unfold.symm
    rw [hc]
    simp only [show p' + 2 - 1 = p' + 1 by omega, show q' + 2 + 1 + 1 = q' + 4 by omega, rep1_succ]
  rw [hEnd] at h7
  exact h1.trans (h2.trans (h3'.trans_reaches (h4.trans (h5.toReaches.trans (h6'.trans h7.toReaches)))))

/-- Macro 4: Both `p` and `q` are prime → merges into `pairCfg (p + q) 2`. -/
theorem pair_both_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    ReachesPlus goldbach19 (pairCfg p q) (pairCfg (p + q) 2) := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  have h1 := pair_p_prime_to_q (q := q' + 2) hp
  have h2 := kernel_prime hq (rep1 (p' + 2) const0) const0
  -- primeExitCfg (q'+2) (rep1 (p'+2) const0) const0
  -- = ⟨Q.q14, b0 ▸ₛ b1 ▸ₛ rep1 (q'+1) (b0 ▸ₛ b0 ▸ₛ rep1 (p'+2) const0), b0, b0 ▸ₛ const0⟩
  have h3 := merge_turn_14 (rep1 (q' + 1) (b0 ▸ₛ b0 ▸ₛ rep1 (p' + 2) const0)) const0
  have h3' : ReachesPlus goldbach19
      (primeExitCfg (q' + 2) (rep1 (p' + 2) const0) const0)
      ⟨Q.q0, rep1 (q' + 1) (b0 ▸ₛ b0 ▸ₛ rep1 (p' + 2) const0), b1, b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0⟩ := by
    unfold primeExitCfg cfgR
    have hc : b0 ▸ₛ const0 = const0 := const0_unfold.symm
    simpa [rep1_succ, hc] using h3
  -- Left scan in state 0 across `q' + 2` ones (cur + q'+1 on left)
  have h4 := scanL_q0_1 (q' + 2) (b0 ▸ₛ b0 ▸ₛ rep1 (p' + 2) const0) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0)
  -- At `0(0)`: `cfgL Q.q0 (b0 ▸ₛ b0 ▸ₛ rep1 (p'+2) const0) (rep1 (q'+2) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0))`
  -- Step 5: `0(0) -> 1L10`, Step 6: `10(0) -> 1R15`
  have h5 : step goldbach19
              (cfgL Q.q0 (b0 ▸ₛ b0 ▸ₛ rep1 (p' + 2) const0) (rep1 (q' + 2) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0))) =
            some ⟨Q.q10, rep1 (p' + 2) const0, b0, b1 ▸ₛ rep1 (q' + 2) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0)⟩ := rfl
  have h6 : step goldbach19
              ⟨Q.q10, rep1 (p' + 2) const0, b0, b1 ▸ₛ rep1 (q' + 2) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0)⟩ =
            some (cfgR Q.q15 (b1 ▸ₛ rep1 (p' + 2) const0) (rep1 (q' + 3) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0))) := rfl
  -- Right scan in state 15 across `q' + 3` ones
  have h7 := scanR_q15_1 (q' + 3) (b1 ▸ₛ rep1 (p' + 2) const0) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0)
  -- Now we have `p' + q' + 6` ones on the left of `[15:0]`, and `b1 ▸ₛ b1 ▸ₛ const0` on the right!
  have h7Eq : cfgR Q.q15 (rep1 (q' + 3) (b1 ▸ₛ rep1 (p' + 2) const0)) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0) =
              ⟨Q.q15, b1 ▸ₛ b1 ▸ₛ rep1 (p' + q' + 4) const0, b0, b1 ▸ₛ b1 ▸ₛ const0⟩ := by
    unfold cfgR
    simp only [scons_zero, stail_scons]
    congr 1
    have hL1 : b1 ▸ₛ rep1 (p' + 2) const0 = rep1 (p' + 3) const0 := rfl
    rw [hL1, ← rep1_add, show (q' + 3) + (p' + 3) = (p' + q' + 4) + 2 by omega]
    rfl
  rw [h7Eq] at h7
  -- 4-step shift at `15(0)`
  have h8 := shift_15_one (rep1 (p' + q' + 4) const0) (b1 ▸ₛ const0)
  -- Left scan across `p' + q' + 4` ones
  have h9 := left_scan_16 (p' + q' + 4) const0 (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0)
  -- Left bounce (since `p' + q' + 4 ≥ 1`)
  have h10 := left_bounce_16 (rep1 (p' + q' + 3) (b0 ▸ₛ rep1 3 const0))
  have hEnd : (⟨Q.q14, const0, b1, b1 ▸ₛ rep1 (p' + q' + 3) (b0 ▸ₛ rep1 3 const0)⟩ : Cfg) =
              pairCfg ((p' + 2) + (q' + 2)) 2 := by
    unfold pairCfg entryCfg
    have hc : b0 ▸ₛ const0 = const0 := const0_unfold.symm
    rw [hc]
    simp only [show (p' + 2) + (q' + 2) = (p' + q' + 3) + 1 by omega, rep1_succ]
  rw [hEnd] at h10
  have h9' : Reaches goldbach19
      ⟨Q.q16, rep1 (p' + q' + 4) const0, b1, b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ const0⟩
      ⟨Q.q16, const0, b1, b1 ▸ₛ rep1 (p' + q' + 3) (b0 ▸ₛ rep1 3 const0)⟩ := by
    simpa [rep1_succ, rep1_zero] using h9
  exact h1.trans (h2.trans (h3'.trans_reaches
    (h4.trans ((Reaches.single h5).trans ((Reaches.single h6).trans
      (h7.trans (h8.toReaches.trans (h9'.trans h10.toReaches))))))))

end Goldbach19
