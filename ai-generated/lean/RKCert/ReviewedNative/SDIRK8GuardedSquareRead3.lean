module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareCoordinate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open ScalarFibreReduction.Guarded
open scoped Matrix

set_option maxHeartbeats 3000000 in
theorem row3 {R : Type*} [CommRing R] (u : Fin 13→R) (j : Fin 5) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u) 3 j=(code 3 j).value u:=by
  rw [ring_sparse]
  fin_cases j
  · change sparseComm u 1 3=(cell30).value u
    simp [cell30,Term.value]
    ring
  · change sparseComm u (sparseMark u 1) 3=(cell31).value u
    simp [cell31,Term.value]
    ring
  · change sparseComm u (sparseMark u (sparseMark u 1)) 3=(cell32).value u
    simp [cell32,Term.value]
    ring
  · change sparseComm u (sparseApply u (sparseApply u 1)) 3=(cell33).value u
    simp [cell33,Term.value]
    ring
  · change (sparseDefect u 3)^2=(cell34).value u
    simp [cell34,Term.value]
    ring

end RKResearch.Certified.Graded.GuardedSquare
