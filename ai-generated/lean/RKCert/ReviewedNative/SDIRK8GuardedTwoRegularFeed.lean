module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.RegularRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.Two
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
local notation "val" => IntegerPolyRootReplay.eval

def feedArgs : Fin 2→ZP:=![oppositeValue,betaRes]
def feedW : Witness:=⟨[283,450,971,845,331,736,211,976,435,395,730,407,925,927,515,233,875,248,784,393,306,621,557,886,566,355,961,205,603,332,540,244,828,360,710,579,790,331,584,693,735,413,100,724,322,318,636,976,959,181,617,31,406,645,575,152,903,462,595,295,185,692,389,122,770,24,746,416,581,754,991,512,334,174,344,773,832,143,19,402,732,235,193],[349,648,1701,2383,2800,2969,3635,3984,5226,5596,6584,7160,8503,8483,9556,9251,9585,10080,10073,11670,11820,13054,13434,14451,14756,15756,14802,15983,16729,17559,17396,18064,17931,19662,19403,20331,20889,20850,20937,22536,23963,23406,24139,23552,24506,25202,25412,24562,27620,26159,27520,25857,26670,27685,27150,29806,28360,31161,30825,32882,31353,32837,32892,32853,33149,36433,34656,36915,35594,38785,38745,39236,37057,40859,38097,41144,40229,40413,42362,41455,44560,42348,43754,44209,42472,43043,42437,43392,40764,41067,39521,39446,39248,38409,35697,36557,34909,34717,35798,34400,34157,34654,33817,33507,30005,33257,29990,31810,29149,28884,29138,26825,26775,28038,26754,26799,26464,24882,23881,22956,23436,23007,21505,22035,20893,21355,20172,21243,20089,18706,17907,16783,18979,17465,17255,17788,16782,17026,16308,14539,14224,13208,11903,11941,11771,11253,10853,10023,9489,8412,9105,7122,6698,6249,4959,5166,5112,4473,4107,3463,3340,2961,2554,1859,1662,846,343],8589934592⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem feedCheck : feedW.check 1009 diagonal feedRes (feedN.substitute feedArgs)=true:=by decide
theorem feedValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 2→K)
    (hy : ∀i,Presented f q (y i) (val (feedArgs i) B.residue)) :
    Presented f q (feedN.value y) (val feedRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y feedArgs hy feedN feedW feedCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.RegularRows
