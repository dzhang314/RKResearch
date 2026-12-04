module

public import RKCert.ReviewedNative.SDIRK8GuardedOneRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def tArgs : Fin 2→ZP:=![([0,1] : ZP),oppositeValue]
def tW : Witness:=⟨[100],[56,6,22,98,48,60,54,98,53,11,80,14,8,25,42,78,96,99,47,52,89,60,48,28,70,35,100,53,79,41,81,8,60,70,4,100,48,39,66,40,10,38,9,81,77,85,90,95,70,71,74,25,2,82,66,5,68,63,29,80,53,21,98,4,49,30,17,64,87,72,38,57,18,9,7,60,26,17,89,50,18,79,91,93,18,50,38,57,100,62,60,17,31,29,55,80,72],16777216⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem tCheck : tW.check 1009 diagonal tRes (tN.substitute tArgs)=true:=by decide
theorem tValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 2→K)
    (hy : ∀i,Presented f q (y i) (val (tArgs i) B.residue)) :
    Presented f q (tN.value y) (val tRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y tArgs hy tN tW tCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
