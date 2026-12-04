module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareCoordinate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open ScalarFibreReduction.Guarded
open scoped Matrix

set_option maxHeartbeats 3000000 in
theorem row2 {R : Type*} [CommRing R] (u : Fin 13→R) (j : Fin 5) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u) 2 j=(code 2 j).value u:=by
  rw [ring_sparse]
  fin_cases j
  · change sparseComm u 1 2=(cell20).value u
    simp [cell20,Term.value]
    ring
  · change sparseComm u (sparseMark u 1) 2=(cell21).value u
    simp [cell21,Term.value]
    ring
  · change sparseComm u (sparseMark u (sparseMark u 1)) 2=(cell22).value u
    simp [cell22,Term.value]
    ring
  · change sparseComm u (sparseApply u (sparseApply u 1)) 2=(cell23).value u
    simp [cell23,Term.value]
    ring
  · change (sparseDefect u 2)^2=(cell24).value u
    simp [cell24,Term.value]
    ring

end RKResearch.Certified.Graded.GuardedSquare
