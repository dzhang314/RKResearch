module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.Two
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def yArgs : Fin 2→ZP:=![xResidue,([0,1] : ZP)]
def yW : Witness:=⟨[],[],131072⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem yCheck : yW.check 1009 diagonal yRes (yN.substitute yArgs)=true:=by decide
theorem yValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 2→K)
    (hy : ∀i,Presented f q (y i) (val (yArgs i) B.residue)) :
    Presented f q (yN.value y) (val yRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y yArgs hy yN yW yCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.LateRows
