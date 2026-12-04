module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.Two
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def rArgs : Fin 3→ZP:=![h10Residue,aResidue,h10aResidue]
def rW : Witness:=⟨[214,838,27,518,152,645,654,279,778,500,345,875,590,244,635,215,853,458,16,576,253,367,977,626,438,908,126,94,816,263,188,82,781,177,258,675,112,844,722,523,493,842,332,919,20,931,287,734,971,964,310,14,597,746,738,120,780,392,311,217,706,128,465,962,442,872,285,731,467,20,324,203,1008,352,512,485,545,303,72,892,901,385,725],[88,340,50,-156,72,-186,378,-589,323,-709,276,-196,48,-165,-452,-345,-812,-56,-1010,325,-1027,-727,-1239,-793,-1720,-1975,-2123,-2097,-1649,-2886,-2433,-2611,-1537,-1472,-2786,-1311,-4250,-2194,-2372,-2668,-3910,-1900,-2268,-3339,-2619,-3254,-2104,-2844,-2169,-3149,-3437,-2114,-2889,-3279,-2400,-2299,-4116,-2805,-2801,-3182,-1399,-3052,-3168,-3266,-2682,-1547,-3697,-1352,-1533,-1839,-4615,-2271,-4212,-3474,-1278,-1739,-2337,-3438,-2908,-3893,-2620,-4695,-3736,-4537,-4624,-3922,-4144,-3219,-5213,-4320,-5147,-3324,-4302,-3867,-2976,-5055,-6245,-4855,-4788,-3552,-3515,-3020,-3171,-4240,-3268,-3564,-5045,-2639,-3254,-1985,-2372,-2163,-463,-1796,-1289,-2226,-1733,-113,-224,-675,627,-2418,-2564,-1413,-2578,-1803,-3315,-445,-1357,-850,-1039,-1475,-1114,-1549,-502,-1680,-729,-491,-1644,-1859,-2417,-2543,-1810,-1533,-1076,-1663,-909,-568,-1705,-898,-1612,-1868,-2074,-1843,-1424,-1965,-530,-673,-2284,-1116,-1318,-1170,-741,-436,25,-913,-185],4294967296⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem rCheck : rW.check 1009 diagonal rRes (rN.substitute rArgs)=true:=by decide
theorem rValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 3→K)
    (hy : ∀i,Presented f q (y i) (val (rArgs i) B.residue)) :
    Presented f q (rN.value y) (val rRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y rArgs hy rN rW rCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.LateRows
