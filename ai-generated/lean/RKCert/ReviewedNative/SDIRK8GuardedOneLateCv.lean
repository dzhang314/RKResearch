module

public import RKCert.ReviewedNative.SDIRK8GuardedOneLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def cvArgs : Fin 1→ZP:=![RegularRows.betaRes]
def cvW : Witness:=⟨[],[-2,-3,-2,-3,-3,-3,-1,-1,-3,-3,-3,-3,-1,-3,-1,-1,-3,-3,-2,-1,-2,-1,-1,-3,-2,-2,-3,-3,-1,-2,-3,-2,-2,-2,-3,-3,-3,-3,-3,-3,-1,-3,-2,-1,-1,-3,-1,-1,-2,-2,-2,-2,-3,-2,-3,-3,-2,-2,-1,-3,-1,-1,-1,-2,-1,-2,-1,-2,-2,-3,-1,-2,-2,-2,-3,-3,0,-3,-2,-3,-2,-3,-2,-1,-2,-1,-3,-3,-3,-2,-2,-3,-2,-1,-2,-1],524288⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem cvCheck : cvW.check 1009 diagonal cvRes (cvN.substitute cvArgs)=true:=by decide
theorem cvValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 1→K)
    (hy : ∀i,Presented f q (y i) (val (cvArgs i) B.residue)) :
    Presented f q (cvN.value y) (val cvRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y cvArgs hy cvN cvW cvCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
