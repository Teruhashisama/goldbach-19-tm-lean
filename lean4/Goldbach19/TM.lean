/-
  Goldbach19/TM.lean
  Minimal trusted computing base (TCB) for the 19-state 2-symbol blank-tape
  Goldbach Turing machine `goldbach_19_k14_boot`:
  - Exact 19-state, 2-symbol transition table + `rfl` checks for both TNF and 0-start formats
  - Textbook `Int → Bool` blank-tape semantics (`StdCfg`, `stdBlank`, `stdStep`, `StdSteps`, `stdHalts`)
  - Determinism & non-halting theorem (`not_stdHalts_of_unbounded`)
  - Functional stream-side semantics (`Cfg`, `step`, `Steps`, `Reaches`, `ReachesPlus`) with exact bisimulation `steps_toStd`
  - Universal finite-window reflection engine (`WinCfg`, `winRun`, `winRun_sound`)
-/

namespace Goldbach19

/-! ### 1. Standard 19-State, 2-Symbol Turing Machine Definition -/

inductive Q where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9
  | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18
  deriving DecidableEq, Repr

inductive Dir where
  | L | R
  deriving DecidableEq, Repr

abbrev Sym := Bool
abbrev b0 : Sym := false
abbrev b1 : Sym := true

abbrev Trans := Option (Sym × Dir × Q)
abbrev TM := Q → Sym → Trans

/-- The 19-state, 2-symbol blank-tape Goldbach Turing machine `goldbach_19_k14_boot`.
    37 defined transitions and a single halting transition `(Q.q2, b0)`. -/
def goldbach19 : TM
  | Q.q0,  false => some (b1, Dir.L, Q.q10)
  | Q.q0,  true  => some (b1, Dir.L, Q.q0)
  | Q.q1,  false => some (b0, Dir.R, Q.q12)
  | Q.q1,  true  => some (b0, Dir.L, Q.q1)
  | Q.q2,  false => none
  | Q.q2,  true  => some (b1, Dir.R, Q.q3)
  | Q.q3,  false => some (b0, Dir.R, Q.q14)
  | Q.q3,  true  => some (b0, Dir.L, Q.q4)
  | Q.q4,  false => some (b1, Dir.L, Q.q18)
  | Q.q4,  true  => some (b1, Dir.L, Q.q13)
  | Q.q5,  false => some (b1, Dir.R, Q.q12)
  | Q.q5,  true  => some (b0, Dir.L, Q.q5)
  | Q.q6,  false => some (b1, Dir.R, Q.q6)
  | Q.q6,  true  => some (b0, Dir.R, Q.q7)
  | Q.q7,  false => some (b1, Dir.R, Q.q8)
  | Q.q7,  true  => some (b1, Dir.R, Q.q7)
  | Q.q8,  false => some (b0, Dir.L, Q.q0)
  | Q.q8,  true  => some (b0, Dir.L, Q.q11)
  | Q.q9,  false => some (b1, Dir.L, Q.q16)
  | Q.q9,  true  => some (b1, Dir.R, Q.q2)
  | Q.q10, false => some (b1, Dir.R, Q.q15)
  | Q.q10, true  => some (b1, Dir.R, Q.q9)
  | Q.q11, false => some (b1, Dir.L, Q.q5)
  | Q.q11, true  => some (b1, Dir.L, Q.q11)
  | Q.q12, false => some (b0, Dir.R, Q.q6)
  | Q.q12, true  => some (b1, Dir.L, Q.q1)
  | Q.q13, false => some (b0, Dir.L, Q.q1)
  | Q.q13, true  => some (b0, Dir.L, Q.q13)
  | Q.q14, false => some (b0, Dir.R, Q.q4)
  | Q.q14, true  => some (b0, Dir.R, Q.q9)
  | Q.q15, false => some (b0, Dir.R, Q.q17)
  | Q.q15, true  => some (b1, Dir.R, Q.q15)
  | Q.q16, false => some (b0, Dir.R, Q.q3)
  | Q.q16, true  => some (b0, Dir.L, Q.q10)
  | Q.q17, false => some (b0, Dir.L, Q.q9)
  | Q.q17, true  => some (b1, Dir.L, Q.q4)
  | Q.q18, false => some (b1, Dir.L, Q.q8)
  | Q.q18, true  => some (b0, Dir.L, Q.q16)

def allStates : List Q :=
  [Q.q0, Q.q1, Q.q2, Q.q3, Q.q4, Q.q5, Q.q6, Q.q7, Q.q8, Q.q9,
   Q.q10, Q.q11, Q.q12, Q.q13, Q.q14, Q.q15, Q.q16, Q.q17, Q.q18]

def fmtQAlpha : Q → String
  | Q.q0  => "A" | Q.q1  => "B" | Q.q2  => "C" | Q.q3  => "D" | Q.q4  => "E"
  | Q.q5  => "F" | Q.q6  => "G" | Q.q7  => "H" | Q.q8  => "I" | Q.q9  => "J"
  | Q.q10 => "K" | Q.q11 => "L" | Q.q12 => "M" | Q.q13 => "N" | Q.q14 => "O"
  | Q.q15 => "P" | Q.q16 => "Q" | Q.q17 => "R" | Q.q18 => "S"

def fmtQNum : Q → String
  | Q.q0  => "0"  | Q.q1  => "1"  | Q.q2  => "2"  | Q.q3  => "3"  | Q.q4  => "4"
  | Q.q5  => "5"  | Q.q6  => "6"  | Q.q7  => "7"  | Q.q8  => "8"  | Q.q9  => "9"
  | Q.q10 => "10" | Q.q11 => "11" | Q.q12 => "12" | Q.q13 => "13" | Q.q14 => "14"
  | Q.q15 => "15" | Q.q16 => "16" | Q.q17 => "17" | Q.q18 => "18"

def fmtTrans (fmtQ : Q → String) : Trans → String
  | none => "---"
  | some (w, d, q) =>
    (if w then "1" else "0") ++ (match d with | Dir.L => "L" | Dir.R => "R") ++ fmtQ q

def fmtTNF (tm : TM) : String :=
  String.intercalate "_" <|
    allStates.map fun q =>
      fmtTrans fmtQAlpha (tm q false) ++ fmtTrans fmtQAlpha (tm q true)

def fmtZeroStart (tm : TM) : String :=
  String.intercalate ", " <|
    allStates.map fun q =>
      fmtQNum q ++ ":" ++ fmtTrans fmtQNum (tm q false) ++ " " ++ fmtTrans fmtQNum (tm q true)

set_option maxRecDepth 4096 in
theorem goldbach19_tnf_string :
    fmtTNF goldbach19 =
      "1LK1LA_0RM0LB_---1RD_0RO0LE_1LS1LN_1RM0LF_1RG0RH_1RI1RH_0LA0LL_1LQ1RC_1RP1RJ_1LF1LL_0RG1LB_0LB0LN_0RE0RJ_0RR1RP_0RD0LK_0LJ1LE_1LI0LQ" := by
  rfl

set_option maxRecDepth 4096 in
theorem goldbach19_zero_start_string :
    fmtZeroStart goldbach19 =
      "0:1L10 1L0, 1:0R12 0L1, 2:--- 1R3, 3:0R14 0L4, 4:1L18 1L13, 5:1R12 0L5, 6:1R6 0R7, 7:1R8 1R7, 8:0L0 0L11, 9:1L16 1R2, 10:1R15 1R9, 11:1L5 1L11, 12:0R6 1L1, 13:0L1 0L13, 14:0R4 0R9, 15:0R17 1R15, 16:0R3 0L10, 17:0L9 1L4, 18:1L8 0L16" := by
  rfl

/-! ### 2. Textbook `Int → Bool` Blank-Tape Semantics -/

structure StdCfg where
  state : Q
  head  : Int
  tape  : Int → Sym

def stdBlank : StdCfg := ⟨Q.q0, 0, fun _ => b0⟩

def stdStep (tm : TM) (c : StdCfg) : Option StdCfg :=
  match tm c.state (c.tape c.head) with
  | none => none
  | some (w, d, q') =>
    let tape' : Int → Sym := fun i => if i = c.head then w else c.tape i
    let head' : Int := match d with | Dir.L => c.head - 1 | Dir.R => c.head + 1
    some ⟨q', head', tape'⟩

def stdHalted (tm : TM) (c : StdCfg) : Prop :=
  stdStep tm c = none

inductive StdSteps (tm : TM) : Nat → StdCfg → StdCfg → Prop where
  | refl (c : StdCfg) : StdSteps tm 0 c c
  | step {n : Nat} {c c1 c2 : StdCfg} :
      stdStep tm c = some c1 → StdSteps tm n c1 c2 → StdSteps tm (n + 1) c c2

/-- A Turing machine halts from the all-zero blank tape if it reaches a halted
    configuration in finitely many steps. -/
def stdHalts (tm : TM) : Prop :=
  ∃ n c, StdSteps tm n stdBlank c ∧ stdHalted tm c

/-- Determinism of `StdSteps`: once a machine reaches a halted configuration at step `n`,
    no valid run from the same start configuration can exceed `n` steps. -/
theorem stdSteps_le_of_halted (tm : TM) :
    ∀ {n k : Nat} {c0 ch c : StdCfg},
      StdSteps tm n c0 ch → stdHalted tm ch → StdSteps tm k c0 c → k ≤ n := by
  intro n
  induction n with
  | zero =>
    intro k c0 ch c h1 hh h2
    cases h1
    cases h2 with
    | refl => exact Nat.le_refl 0
    | step hs _ =>
      unfold stdHalted at hh
      rw [hh] at hs
      cases hs
  | succ n ih =>
    intro k c0 ch c h1 hh h2
    cases h1 with
    | step hs1 hrest1 =>
      cases h2 with
      | refl => exact Nat.zero_le _
      | step hs2 hrest2 =>
        rw [hs1] at hs2
        cases hs2
        exact Nat.succ_le_succ (ih hrest1 hh hrest2)

theorem not_stdHalts_of_unbounded (tm : TM)
    (hunb : ∀ m : Nat, ∃ k c, m ≤ k ∧ StdSteps tm k stdBlank c) :
    ¬ stdHalts tm := by
  intro ⟨n, ch, hsteps, hh⟩
  obtain ⟨k, c, hge, hk⟩ := hunb (n + 1)
  have hle : k ≤ n := stdSteps_le_of_halted tm hsteps hh hk
  omega

/-! ### 3. Functional Stream-Side Representation -/

abbrev Side := Nat → Sym

def const0 : Side := fun _ => b0

def scons (b : Sym) (s : Side) : Side
  | 0     => b
  | n + 1 => s n

def stail (s : Side) : Side := fun n => s (n + 1)

infixr:67 " ▸ₛ " => scons

def sapp : List Sym → Side → Side
  | [], s      => s
  | b :: bs, s => b ▸ₛ sapp bs s

infixr:65 " ++ₛ " => sapp

def srep (xs : List Sym) : Nat → Side → Side
  | 0, s     => s
  | n + 1, s => xs ++ₛ srep xs n s

abbrev rep0 (n : Nat) (s : Side) : Side := srep [b0] n s
abbrev rep1 (n : Nat) (s : Side) : Side := srep [b1] n s

@[simp] theorem scons_zero (b : Sym) (s : Side) : (b ▸ₛ s) 0 = b := rfl
@[simp] theorem scons_succ (b : Sym) (s : Side) (n : Nat) : (b ▸ₛ s) (n + 1) = s n := rfl
@[simp] theorem stail_scons (b : Sym) (s : Side) : stail (b ▸ₛ s) = s := rfl
@[simp] theorem const0_apply (n : Nat) : const0 n = b0 := rfl
@[simp] theorem stail_const0 : stail const0 = const0 := rfl

theorem const0_unfold : const0 = b0 ▸ₛ const0 := by
  funext n; cases n <;> rfl

theorem scons_stail (s : Side) : s 0 ▸ₛ stail s = s := by
  funext n; cases n <;> rfl

@[simp] theorem sapp_nil (s : Side) : ([] ++ₛ s) = s := rfl
@[simp] theorem sapp_cons (b : Sym) (bs : List Sym) (s : Side) :
    ((b :: bs) ++ₛ s) = b ▸ₛ (bs ++ₛ s) := rfl

theorem sapp_append (xs ys : List Sym) (s : Side) :
    (xs ++ ys) ++ₛ s = xs ++ₛ (ys ++ₛ s) := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [sapp, ih]

@[simp] theorem srep_zero (xs : List Sym) (s : Side) : srep xs 0 s = s := rfl
@[simp] theorem srep_succ (xs : List Sym) (n : Nat) (s : Side) :
    srep xs (n + 1) s = xs ++ₛ srep xs n s := rfl

theorem srep_add (xs : List Sym) (m n : Nat) (s : Side) :
    srep xs (m + n) s = srep xs m (srep xs n s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, srep_succ, srep_succ, ih]

theorem srep_succ_right (xs : List Sym) (n : Nat) (s : Side) :
    srep xs (n + 1) s = srep xs n (xs ++ₛ s) := by
  rw [srep_add]; rfl

@[simp] theorem rep0_zero (s : Side) : rep0 0 s = s := rfl
@[simp] theorem rep1_zero (s : Side) : rep1 0 s = s := rfl
@[simp] theorem rep0_succ (n : Nat) (s : Side) : rep0 (n + 1) s = b0 ▸ₛ rep0 n s := rfl
@[simp] theorem rep1_succ (n : Nat) (s : Side) : rep1 (n + 1) s = b1 ▸ₛ rep1 n s := rfl

theorem rep0_add (m n : Nat) (s : Side) : rep0 (m + n) s = rep0 m (rep0 n s) :=
  srep_add [b0] m n s

theorem rep1_add (m n : Nat) (s : Side) : rep1 (m + n) s = rep1 m (rep1 n s) :=
  srep_add [b1] m n s

theorem rep0_succ_right (n : Nat) (s : Side) : rep0 (n + 1) s = rep0 n (b0 ▸ₛ s) :=
  srep_succ_right [b0] n s

theorem rep1_succ_right (n : Nat) (s : Side) : rep1 (n + 1) s = rep1 n (b1 ▸ₛ s) :=
  srep_succ_right [b1] n s

theorem rep0_const0 (n : Nat) : rep0 n const0 = const0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep0_succ, ih, ← const0_unfold]

/-! ### 4. Stream-Side Configuration, Multi-Step Relation & Bisimulation -/

structure Cfg where
  state : Q
  left  : Side
  cur   : Sym
  right : Side

def blankCfg : Cfg := ⟨Q.q0, const0, b0, const0⟩

/-- Facing right: `cfgR q l r` places the head on `r 0` with right tail `stail r`. -/
abbrev cfgR (q : Q) (l r : Side) : Cfg := ⟨q, l, r 0, stail r⟩

def step (tm : TM) (c : Cfg) : Option Cfg :=
  match tm c.state c.cur with
  | none => none
  | some (w, Dir.R, q') => some ⟨q', w ▸ₛ c.left, c.right 0, stail c.right⟩
  | some (w, Dir.L, q') => some ⟨q', stail c.left, c.left 0, w ▸ₛ c.right⟩

def isHalted (tm : TM) (c : Cfg) : Prop :=
  step tm c = none

inductive Steps (tm : TM) : Nat → Cfg → Cfg → Prop where
  | refl (c : Cfg) : Steps tm 0 c c
  | step {n : Nat} {c c1 c2 : Cfg} :
      step tm c = some c1 → Steps tm n c1 c2 → Steps tm (n + 1) c c2

def Reaches (tm : TM) (c1 c2 : Cfg) : Prop :=
  ∃ n, Steps tm n c1 c2

def ReachesPlus (tm : TM) (c1 c2 : Cfg) : Prop :=
  ∃ n, 0 < n ∧ Steps tm n c1 c2

theorem Steps.trans {tm : TM} {m n : Nat} {a b c : Cfg}
    (h1 : Steps tm m a b) (h2 : Steps tm n b c) : Steps tm (m + n) a c := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact Steps.step hs (ih h2)

theorem Reaches.refl {tm : TM} (c : Cfg) : Reaches tm c c := ⟨0, Steps.refl c⟩

theorem Reaches.single {tm : TM} {a b : Cfg} (h : step tm a = some b) : Reaches tm a b :=
  ⟨1, Steps.step h (Steps.refl b)⟩

theorem Reaches.trans {tm : TM} {a b c : Cfg}
    (h1 : Reaches tm a b) (h2 : Reaches tm b c) : Reaches tm a c := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, hm.trans hn⟩

theorem ReachesPlus.single {tm : TM} {a b : Cfg} (h : step tm a = some b) : ReachesPlus tm a b :=
  ⟨1, Nat.zero_lt_one, Steps.step h (Steps.refl b)⟩

theorem ReachesPlus.toReaches {tm : TM} {a b : Cfg} (h : ReachesPlus tm a b) : Reaches tm a b := by
  obtain ⟨n, _, hn⟩ := h
  exact ⟨n, hn⟩

theorem ReachesPlus.trans {tm : TM} {a b c : Cfg}
    (h1 : ReachesPlus tm a b) (h2 : ReachesPlus tm b c) : ReachesPlus tm a c := by
  obtain ⟨m, hm0, hm⟩ := h1
  obtain ⟨n, _, hn⟩ := h2
  exact ⟨m + n, by omega, hm.trans hn⟩

theorem ReachesPlus.trans_reaches {tm : TM} {a b c : Cfg}
    (h1 : ReachesPlus tm a b) (h2 : Reaches tm b c) : ReachesPlus tm a c := by
  obtain ⟨m, hm0, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, by omega, hm.trans hn⟩

theorem Reaches.trans_plus {tm : TM} {a b c : Cfg}
    (h1 : Reaches tm a b) (h2 : ReachesPlus tm b c) : ReachesPlus tm a c := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn0, hn⟩ := h2
  exact ⟨m + n, by omega, hm.trans hn⟩

/-- Exact translation from stream-side `Cfg` to textbook `StdCfg` at head position `h`. -/
def toStd (h : Int) (c : Cfg) : StdCfg where
  state := c.state
  head  := h
  tape  := fun i =>
    if i = h then c.cur
    else if h < i then c.right (i - h - 1).toNat
    else c.left (h - i - 1).toNat

theorem toStd_blank : toStd 0 blankCfg = stdBlank := by
  unfold toStd blankCfg stdBlank
  congr 1
  funext i
  by_cases h1 : i = 0
  · simp [h1]
  · by_cases h2 : (0 : Int) < i
    · simp [h1, h2]
    · simp [h1, h2]

theorem step_toStd (tm : TM) (h : Int) (c c' : Cfg) (hs : step tm c = some c') :
    ∃ h', stdStep tm (toStd h c) = some (toStd h' c') := by
  unfold step at hs
  unfold stdStep toStd
  simp only [↓reduceIte]
  cases htr : tm c.state c.cur with
  | none => simp [htr] at hs
  | some t =>
    rcases t with ⟨w, d, q'⟩
    cases d with
    | R =>
      simp only [htr, Option.some.injEq] at hs
      subst hs
      refine ⟨h + 1, ?_⟩
      simp only [Option.some.injEq]
      congr 1
      funext i
      by_cases hi1 : i = h + 1
      · subst hi1
        have hne : h + 1 ≠ h := by omega
        have hlt : h < h + 1 := by omega
        have hz : (h + 1 - h - 1).toNat = 0 := by omega
        simp [hne, hlt, hz]
      · by_cases hi2 : h + 1 < i
        · have hne : i ≠ h := by omega
          have hlt : h < i := by omega
          have hsub : (i - h - 1).toNat = (i - (h + 1) - 1).toNat + 1 := by omega
          simp [hi1, hi2, hne, hlt, hsub, stail]
        · by_cases hi3 : i = h
          · rw [hi3]
            have hnotlt : ¬ (h + 1 < h) := by omega
            have hne1 : h ≠ h + 1 := by omega
            have hz : (h + 1 - h - 1).toNat = 0 := by omega
            simp [hne1, hnotlt, hz, scons]
          · have hnotlt : ¬ (h < i) := by omega
            have hsub : (h + 1 - i - 1).toNat = (h - i - 1).toNat + 1 := by omega
            simp [hi1, hi2, hi3, hnotlt, hsub, scons]
    | L =>
      simp only [htr, Option.some.injEq] at hs
      subst hs
      refine ⟨h - 1, ?_⟩
      simp only [Option.some.injEq]
      congr 1
      funext i
      by_cases hi1 : i = h - 1
      · subst hi1
        have hne : h - 1 ≠ h := by omega
        have hnotlt : ¬ (h < h - 1) := by omega
        have hz : (h - (h - 1) - 1).toNat = 0 := by omega
        simp [hne, hnotlt, hz]
      · by_cases hi2 : h - 1 < i
        · by_cases hi3 : i = h
          · rw [hi3]
            have hne1 : h ≠ h - 1 := by omega
            have hlt1 : h - 1 < h := by omega
            have hz : (h - (h - 1) - 1).toNat = 0 := by omega
            simp [hne1, hlt1, hz, scons]
          · have hlt : h < i := by omega
            have hsub : (i - (h - 1) - 1).toNat = (i - h - 1).toNat + 1 := by omega
            simp [hi1, hi2, hi3, hlt, hsub, scons]
        · have hne : i ≠ h := by omega
          have hnotlt : ¬ (h < i) := by omega
          have hsub : (h - i - 1).toNat = (h - 1 - i - 1).toNat + 1 := by omega
          simp [hi1, hi2, hne, hnotlt, hsub, stail]

theorem steps_toStd (tm : TM) (n : Nat) (h : Int) (c c' : Cfg) (hs : Steps tm n c c') :
    ∃ h', StdSteps tm n (toStd h c) (toStd h' c') := by
  induction hs generalizing h with
  | refl c => exact ⟨h, StdSteps.refl (toStd h c)⟩
  | step h1 _ ih =>
    obtain ⟨h1', hs1⟩ := step_toStd tm h _ _ h1
    obtain ⟨h2', hs2⟩ := ih h1'
    exact ⟨h2', StdSteps.step hs1 hs2⟩

theorem halted_toStd (tm : TM) (h : Int) (c : Cfg) (hh : isHalted tm c) :
    stdHalted tm (toStd h c) := by
  unfold isHalted step at hh
  unfold stdHalted stdStep toStd
  simp only [↓reduceIte]
  cases htr : tm c.state c.cur with
  | none => rfl
  | some t =>
    rcases t with ⟨w, d, q'⟩
    cases d <;> simp [htr] at hh

/-! ### 5. Universal Finite-Window Reflection Engine (`winRun_sound`) -/

structure WinCfg where
  state : Q
  left  : List Sym   -- closest to head is list head
  cur   : Sym
  right : List Sym   -- closest to head is list head
  deriving DecidableEq, Repr

def winStep (tm : TM) (w : WinCfg) : Option WinCfg :=
  match tm w.state w.cur with
  | none => none
  | some (v, Dir.R, q') =>
    match w.right with
    | [] => none
    | r :: rs => some ⟨q', v :: w.left, r, rs⟩
  | some (v, Dir.L, q') =>
    match w.left with
    | [] => none
    | l :: ls => some ⟨q', ls, l, v :: w.right⟩

def winRun (tm : TM) : Nat → WinCfg → Option WinCfg
  | 0, w     => some w
  | n + 1, w =>
    match winStep tm w with
    | none    => none
    | some w' => winRun tm n w'

theorem winStep_sound (tm : TM) (w w' : WinCfg) (h : winStep tm w = some w') (L R : Side) :
    step tm ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩ =
    some ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩ := by
  unfold winStep at h
  unfold step
  cases htr : tm w.state w.cur with
  | none => simp [htr] at h
  | some t =>
    rcases t with ⟨v, d, q'⟩
    cases d with
    | R =>
      cases hr : w.right with
      | nil => simp [htr, hr] at h
      | cons r rs =>
        simp only [htr, hr, Option.some.injEq] at h
        subst h
        rfl
    | L =>
      cases hl : w.left with
      | nil => simp [htr, hl] at h
      | cons l ls =>
        simp only [htr, hl, Option.some.injEq] at h
        subst h
        rfl

theorem winRun_sound (tm : TM) (n : Nat) (w w' : WinCfg) (h : winRun tm n w = some w') (L R : Side) :
    Steps tm n ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩
               ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩ := by
  induction n generalizing w with
  | zero =>
    simp only [winRun, Option.some.injEq] at h
    subst h
    exact Steps.refl _
  | succ n ih =>
    unfold winRun at h
    cases hs : winStep tm w with
    | none => simp [hs] at h
    | some w1 =>
      simp only [hs] at h
      exact Steps.step (winStep_sound tm w w1 hs L R) (ih w1 h)

theorem winRun_reaches (tm : TM) (n : Nat) (w w' : WinCfg) (h : winRun tm n w = some w') (L R : Side) :
    Reaches tm ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩
               ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩ :=
  ⟨n, winRun_sound tm n w w' h L R⟩

theorem winRun_reachesPlus (tm : TM) (n : Nat) (hn : 0 < n) (w w' : WinCfg)
    (h : winRun tm n w = some w') (L R : Side) :
    ReachesPlus tm ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩
                   ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩ :=
  ⟨n, hn, winRun_sound tm n w w' h L R⟩

end Goldbach19
