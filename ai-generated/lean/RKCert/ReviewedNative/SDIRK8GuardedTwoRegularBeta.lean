module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.Two
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def betaArgs : Fin 1→ZP:=![oppositeValue]
def betaW : Witness:=⟨[335,636,681,899,428,237,254,398,734,546,19,803,113,902,279,732,971,832,153,487,141,951,522,679,978,752,847,899,266,989,334,708,483,449,116,970,877,838,958,965,131,494,476,340,382,38,906,761,861,445,338,491,735,539,942,168,33,407,662,932,957,368,667,428,580,361,897,164,16,525,362,619,965,190,602,612,470,474,798,119,160,447,136],[-562,-808,-1109,-585,-986,-937,-1926,-1071,-1132,-1135,-1653,-1212,-1807,-1737,-1427,-1933,-1040,-3103,-2969,-3989,-2929,-5285,-4082,-4568,-3386,-3832,-3706,-3474,-3118,-4240,-3813,-5293,-3969,-3758,-3114,-2631,-1151,-2845,-2608,-3806,-4134,-2685,-3364,-2802,-2968,-1027,-2409,-2251,-1510,-1806,-2288,-3644,-1611,-1499,-1419,-3224,-3298,-2966,-2614,-4059,-2472,-921,-2955,-2326,-2045,-3215,-3022,-6009,-3794,-2937,-196,-2180,-301,-2581,-2753,-5621,-5607,-6527,-4564,-3763,-5023,-2540,-2091,-4057,-3488,-3633,-4766,-4517,-4247,-3458,-1077,-1910,-2694,-1563,-3555,-3785,-4474,-1447,-1465,-1351,-3049,-2096,-2187,-1489,-696,835,1667,967,-837,475,236,126,-2146,-2455,-1503,324,104,2191,599,320,-3292,-2594,-2537,-1147,-1840,-1767,-690,271,-1289,598,-1269,-1800,-2220,-2728,-1258,-1603,-3768,-1046,-2585,-1617,-855,-1062,-551,-508,-1572,-1273,-1307,-1547,-2731,-1987,-1849,-1678,-770,-1112,-1688,-907,-1988,-2134,-1148,-1802,-1074,-1108,-1262,-769,-727,-633,-252],4294967296⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem betaCheck : betaW.check 1009 diagonal betaRes (betaN.substitute betaArgs)=true:=by decide
theorem betaValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 1→K)
    (hy : ∀i,Presented f q (y i) (val (betaArgs i) B.residue)) :
    Presented f q (betaN.value y) (val betaRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y betaArgs hy betaN betaW betaCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.RegularRows
