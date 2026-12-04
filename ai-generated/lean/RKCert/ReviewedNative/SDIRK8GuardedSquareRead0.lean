module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareCoordinate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open ScalarFibreReduction.Guarded
open scoped Matrix

set_option maxHeartbeats 3000000 in
theorem row0 {R : Type*} [CommRing R] (u : Fin 13→R) (j : Fin 5) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u) 0 j=(code 0 j).value u:=by
  rw [ring_sparse]
  fin_cases j
  · change sparseComm u 1 0=(cell00).value u
    simp [cell00,Term.value]
  · change sparseComm u (sparseMark u 1) 0=(cell01).value u
    simp [cell01,Term.value]
    ring
  · change sparseComm u (sparseMark u (sparseMark u 1)) 0=(cell02).value u
    simp [cell02,Term.value]
    ring
  · change sparseComm u (sparseApply u (sparseApply u 1)) 0=(cell03).value u
    simp [cell03,Term.value]
  · change (sparseDefect u 0)^2=(cell04).value u
    simp [cell04,Term.value]
    ring

end RKResearch.Certified.Graded.GuardedSquare
