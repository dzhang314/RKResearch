module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentValuationCore
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The actual six scaled clocks, with their first two equalities
already fixed. Chart proofs need only this one ordinary incidence
family, leaving the large original-tableau adapter outside them. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [CommRing R]

def liftedOrdinaryDeck (U A3 A4 A5 A6 : R) : Fin 6→R := ![1+U,1+2*U,A3,A4,A5,A6]

variable {K : Type*} [Field K]

def RealizedOrdinaryDeckFamily (T : ValuationSubring K) (x U V : T)
    (c4 c5 alpha delta : K) : Prop :=
  ∀ A3 A4 A5 A6 : T, (A3:K)=alpha→(A4:K)=(x:K)*c4→(A5:K)=(x:K)*c5→
    (A6:K)=(x:K)-delta→
    ordinaryDeckMinor (x:K) (U:K) (V:K) (fun j=>(liftedOrdinaryDeck U A3 A4 A5 A6 j:K))=0

theorem lifted_ordinary_first (T : ValuationSubring K) (U A3 A4 A5 A6 : T) :
    IsLocalRing.residue T (liftedOrdinaryDeck U A3 A4 A5 A6 0)=1+IsLocalRing.residue T U := by
  change IsLocalRing.residue T (1+U)=_
  rw [map_add,map_one]

theorem lifted_ordinary_second (T : ValuationSubring K) (U A3 A4 A5 A6 : T) :
    IsLocalRing.residue T (liftedOrdinaryDeck U A3 A4 A5 A6 1)=1+2*IsLocalRing.residue T U := by
  change IsLocalRing.residue T (1+2*U)=_
  rw [map_add,map_one,map_mul,map_ofNat]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
