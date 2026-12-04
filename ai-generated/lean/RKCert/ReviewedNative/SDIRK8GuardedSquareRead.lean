module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareRead0
public import RKCert.ReviewedNative.SDIRK8GuardedSquareRead1
public import RKCert.ReviewedNative.SDIRK8GuardedSquareRead2
public import RKCert.ReviewedNative.SDIRK8GuardedSquareRead3
public import RKCert.ReviewedNative.SDIRK8GuardedSquareRead4
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open ScalarFibreReduction.Guarded

theorem value {R : Type*} [CommRing R] (u : Fin 13→R) (i j : Fin 5) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u) i j=(code i j).value u:=by
  fin_cases i
  · exact row0 u j
  · exact row1 u j
  · exact row2 u j
  · exact row3 u j
  · exact row4 u j

end RKResearch.Certified.Graded.GuardedSquare
