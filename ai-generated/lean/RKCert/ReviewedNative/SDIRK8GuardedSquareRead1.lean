module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareCoordinate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open ScalarFibreReduction.Guarded
open scoped Matrix

set_option maxHeartbeats 3000000 in
theorem row1 {R : Type*} [CommRing R] (u : Fin 13→R) (j : Fin 5) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u) 1 j=(code 1 j).value u:=by
  rw [ring_sparse]
  fin_cases j
  · change sparseComm u 1 1=(cell10).value u
    simp [cell10,Term.value]
    ring
  · change sparseComm u (sparseMark u 1) 1=(cell11).value u
    simp [cell11,Term.value]
    ring
  · change sparseComm u (sparseMark u (sparseMark u 1)) 1=(cell12).value u
    simp [cell12,Term.value]
    ring
  · change sparseComm u (sparseApply u (sparseApply u 1)) 1=(cell13).value u
    simp [cell13,Term.value]
  · change (sparseDefect u 1)^2=(cell14).value u
    simp [cell14,Term.value]
    ring

end RKResearch.Certified.Graded.GuardedSquare
