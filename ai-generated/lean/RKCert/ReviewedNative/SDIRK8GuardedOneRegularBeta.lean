module

public import RKCert.ReviewedNative.SDIRK8GuardedOneRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def betaArgs : Fin 1→ZP:=![oppositeValue]
def betaW : Witness:=⟨[85,869,755,381,665,986,630,301,941,631,761,700,342,168,666,315,652,514,909,719,568,3,477,536,1000,517,393,534,842,718,701,935,524,456,953,937,634,100,910,885,364,338,773,230,317,85,232,602,507,689,564,827,151,169,818,375,431,495,751,583,706,329,974,207,568,548,723,102,45,753,284,303,801,724,825,138,672,1008,770,215,355,336,76,649,81,866,320,115,786,274,718,376,886,3,515],[-906,-1279,-1698,-1571,-943,-403,-969,-306,-286,-1125,-1473,-1078,-2214,-2788,-3091,-2033,-1175,-1978,-1811,-1981,-1640,456,555,544,1374,1148,184,1436,2106,1264,2352,3043,3296,3809,3972,2897,3542,3592,3268,4310,1999,2660,2037,1118,3193,2781,1970,2140,3609,2255,2408,1876,1288,1084,2774,2695,1064,1479,-303,1150,292,875,1895,672,2792,3157,659,2935,3255,3472,1437,2240,2263,4097,3600,3660,6302,7142,3425,5955,6707,5622,4764,4186,7304,5612,6564,3135,4342,3483,1412,3107,5260,5909,4770,5081,2961,6220,3283,3178,3867,4628,2946,2846,5100,4697,6863,6376,5432,7494,6085,7422,6152,6813,4699,4904,6763,4461,7975,4607,6099,5633,3458,4916,3674,3300,4170,2583,1620,2713,2369,2910,1642,3261,2434,1852,2533,2593,2334,1275,-53,1663,447,671,1583,2340,1338,2615,1658,1890,2743,2894,3458,3516,4451,3285,3644,1833,2733,2313,2117,2657,1838,2580,1925,2425,3083,2616,3080,1833,2317,2395,1472,2119,218,-265,-621,-901,-876,-181,84,350,249,297,1086,456,1012,896,836,349,249],8589934592⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem betaCheck : betaW.check 1009 diagonal betaRes (betaN.substitute betaArgs)=true:=by decide
theorem betaValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 1→K)
    (hy : ∀i,Presented f q (y i) (val (betaArgs i) B.residue)) :
    Presented f q (betaN.value y) (val betaRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y betaArgs hy betaN betaW betaCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.RegularRows
