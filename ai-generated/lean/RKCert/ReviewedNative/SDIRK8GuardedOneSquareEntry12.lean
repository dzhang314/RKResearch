module

public import RKCert.ReviewedNative.SDIRK8GuardedOneSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.One

def entry12JChunk0 : ZP:=[122,564,384,443,1165,1093,947,1047,1343,1033,538,860,560,193,363,700,1180,1550,1558,1064,923,1261,1147,836,668,898,906,1262,1195,1130,979,1021,620,773,987,604,1088,1054,764,925,743,378,433,447,995,1347,1412,1504]
def entry12JChunk1 : ZP:=[1530,1320,1213,1133,616,323,950,1058,520,821,1018,764,1036,972,682,1063,635,562,582,459,897,1333,1233,861,782,477,192,243,673,599,498,1064,976,598,1060,1491,1408,764,666,746,961,1390,1233,931,525,443,559,859]
def entry12JChunk2 : ZP:=[1218,1105,361]
def entry12Witness : Witness:=⟨[216,975,507],(entry12JChunk0++entry12JChunk1++entry12JChunk2),8589934592⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem entry12Check : entry12Witness.check 1009 diagonal (matrixValue 1 2) ((code 1 2).substitute input)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.GuardedInverse
