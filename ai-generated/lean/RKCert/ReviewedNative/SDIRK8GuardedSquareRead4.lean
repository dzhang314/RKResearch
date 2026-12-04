module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareCoordinate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open ScalarFibreReduction.Guarded
open scoped Matrix

set_option maxHeartbeats 3000000 in
theorem row4 {R : Type*} [CommRing R] (u : Fin 13→R) (j : Fin 5) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u) 4 j=(code 4 j).value u:=by
  rw [ring_sparse]
  fin_cases j
  · change sparseComm u 1 4=(cell40).value u
    simp [cell40,Term.value]
    ring
  · change sparseComm u (sparseMark u 1) 4=(cell41).value u
    simp [cell41,Term.value]
    ring
  · change sparseComm u (sparseMark u (sparseMark u 1)) 4=(cell42).value u
    simp [cell42,Term.value]
    ring
  · change sparseComm u (sparseApply u (sparseApply u 1)) 4=(cell43).value u
    simp [cell43,Term.value]
    ring
  · change (sparseDefect u 4)^2=(cell44).value u
    simp [cell44,Term.value]
    ring

end RKResearch.Certified.Graded.GuardedSquare
