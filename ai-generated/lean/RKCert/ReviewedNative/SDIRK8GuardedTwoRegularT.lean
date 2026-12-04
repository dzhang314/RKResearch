module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.Two
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def tArgs : Fin 2→ZP:=![([0,1] : ZP),oppositeValue]
def tW : Witness:=⟨[165],[78,70,23,36,9,44,37,118,42,152,122,136,142,93,2,4,18,28,36,135,53,28,140,23,23,5,122,134,73,33,103,56,74,102,54,75,67,105,71,157,25,62,9,47,9,114,67,53,10,3,23,13,130,100,33,120,49,137,61,51,20,16,102,156,138,127,111,151,117,105,105,125,22,14,45,134,25,126,8,68,131,43,148,64,91],16777216⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem tCheck : tW.check 1009 diagonal tRes (tN.substitute tArgs)=true:=by decide
theorem tValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 2→K)
    (hy : ∀i,Presented f q (y i) (val (tArgs i) B.residue)) :
    Presented f q (tN.value y) (val tRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y tArgs hy tN tW tCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.RegularRows
