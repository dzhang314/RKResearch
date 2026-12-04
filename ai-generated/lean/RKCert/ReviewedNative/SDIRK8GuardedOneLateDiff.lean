module

public import RKCert.ReviewedNative.SDIRK8GuardedOneLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def diffArgs : Fin 2→ZP:=![xResidue,aResidue]
def diffW : Witness:=⟨[],[0,-1,0,-1,0,0,-1,0,0,-1,-1,0,0,0,-1,-1,0,-1,-1,0,0,-1,-1,-1,-1,-1,-1,-1,0,0,-1,0,0,-1,-1,-1,0,-1,0,-1,-1,-1,0,-1,-1,0,-1,-1,-1,-1,0,-1,0,0,0,-1,0,0,0,0,-1,-1,0,-1,0,0,0,0,0,-1,0,-1,-1,-1,0,0,0,-1,0,-1,0,0,-1,-1,-1,0,-1,-1,0,0,-1,-1,-1,-1,0,-1],262144⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem diffCheck : diffW.check 1009 diagonal diffRes (diffN.substitute diffArgs)=true:=by decide
theorem diffValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 2→K)
    (hy : ∀i,Presented f q (y i) (val (diffArgs i) B.residue)) :
    Presented f q (diffN.value y) (val diffRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y diffArgs hy diffN diffW diffCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
