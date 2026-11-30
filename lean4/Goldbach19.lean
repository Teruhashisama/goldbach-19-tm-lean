import Goldbach19.TM
import Goldbach19.Kernel
import Goldbach19.Outer
import Goldbach19.Main

/-!
  Top-level entry point for the zero-Mathlib Lean 4.16.0 formal proof of the
  19-state, 2-symbol blank-tape Goldbach Turing machine `goldbach_19_k14_boot`.
-/

#print axioms Goldbach19.goldbach19_tnf_string
#print axioms Goldbach19.goldbach19_zero_start_string
#print axioms Goldbach19.goldbach19_halts_iff_not_goldbach
#print axioms Goldbach19.goldbach19_halts_iff_goldbach_false
