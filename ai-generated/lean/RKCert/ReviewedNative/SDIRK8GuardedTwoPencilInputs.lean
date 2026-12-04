module

public import RKCert.ReviewedNative.SDIRK8GuardedClockTerms
public import RKCert.ReviewedNative.ScalarFibreGuardedSolve
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPencilC00
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPencilC01
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPencilH00
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPencilH01
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPencilH10
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPencilH10A
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPencilH11
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPencilH11A

import Mathlib.Tactic.FinCases
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.Two
open ScalarFibreReduction ScalarFibreReduction.Guarded FibreClock
local notation "val" => IntegerPolyRootReplay.eval

def pencilValues : Fin 10→ZP:=![h00Residue,h01Residue,h10Residue,h10aResidue,h11Residue,h11aResidue,h10aResidue,h11aResidue,c00Residue,c01Residue]

theorem pencil_paired {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (v : K) (h : Presented f q v (val oppositeValue B.residue)) :
    ∀i,Presented f q (source dataTwo B.physical v i) (val (pencilValues i) B.residue):=by
  intro i
  fin_cases i
  · exact h00Paired B v h
  · exact h01Paired B v h
  · exact h10Paired B v h
  · exact h10aPaired B v h
  · exact h11Paired B v h
  · exact h11aPaired B v h
  · exact h10aPaired B v h
  · exact h11aPaired B v h
  · exact c00Paired B v h
  · exact c01Paired B v h

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo
