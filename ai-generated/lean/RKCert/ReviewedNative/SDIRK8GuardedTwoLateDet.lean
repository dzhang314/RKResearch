module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.Two
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def detArgs : Fin 4→ZP:=![cuRes,hvRes,cvRes,huRes]
def detW : Witness:=⟨[570,733,444,317,622,352,519,371,270,762,986,936,92,302,635,104,387,670,112,543,833,191,333,150,580,759,685,30,353,462,991,834,377,8,13,777,356,490,361,491,442,512,390,771,595,477,219,454,120,4,923,302,196,33,243,609,695,493,11,333,692,323,386,416,287,403,231,152,582,386,1001,853,499,912,897,578,618,257,106,735,584,961,201],[664,756,957,1328,1343,2227,2262,3192,2243,3710,4055,5441,5792,5758,4724,4543,5031,4868,5043,4960,7484,6752,6466,6909,6911,5744,6631,6808,6553,8180,8032,8405,9138,7928,6921,8382,10117,9608,10763,10156,11246,10222,11181,10660,10079,12019,11637,12013,11741,11665,14621,11508,14185,10266,11177,13193,15171,15107,12027,17335,11590,16647,15438,15324,15086,14182,17140,16937,16409,19033,16775,21100,18874,20979,19690,21363,20861,20806,22013,19034,22196,20369,24890,22350,22515,22691,21754,21336,20419,18781,20562,19137,19895,18906,21173,17357,19856,17038,16975,19135,18112,20208,17357,17285,14419,15849,16234,17970,16498,17793,15215,17829,15590,15381,14516,15202,11465,13925,14893,13111,14820,14195,12398,14145,12346,13435,12923,11908,10999,9020,11620,9684,12101,10508,11169,10060,12097,11252,10380,11242,10361,10001,10476,9100,9256,9944,7087,7785,6629,7076,6420,6441,5776,5079,4970,4293,4410,3016,3005,1690,1718,2464,1753,2574,1684,1189,582],8589934592⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem detCheck : detW.check 1009 diagonal detRes (detN.substitute detArgs)=true:=by decide
theorem detValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 4→K)
    (hy : ∀i,Presented f q (y i) (val (detArgs i) B.residue)) :
    Presented f q (detN.value y) (val detRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y detArgs hy detN detW detCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.LateRows
