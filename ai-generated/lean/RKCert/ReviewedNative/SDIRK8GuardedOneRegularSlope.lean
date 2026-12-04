module

public import RKCert.ReviewedNative.SDIRK8GuardedOneRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def slopeArgs : Fin 1→ZP:=![oppositeValue]
def slopeW : Witness:=⟨[],[2,2,2,1,1,0,1,0,2,2,1,2,2,2,2,0,0,2,2,0,0,0,0,1,0,1,1,1,0,2,0,0,1,0,2,0,0,0,2,0,2,1,0,1,0,2,0,1,1,2,2,0,2,2,1,2,0,2,2,0,2,0,1,0,1,1,0,0,0,1,2,1,1,0,1,0,0,0,1,1,0,0,1,0,0,1,1,2,2,1,2,1,0,0,0,1],524288⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem slopeCheck : slopeW.check 1009 diagonal slopeRes (slopeN.substitute slopeArgs)=true:=by decide
theorem slopeValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 1→K)
    (hy : ∀i,Presented f q (y i) (val (slopeArgs i) B.residue)) :
    Presented f q (slopeN.value y) (val slopeRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y slopeArgs hy slopeN slopeW slopeCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
