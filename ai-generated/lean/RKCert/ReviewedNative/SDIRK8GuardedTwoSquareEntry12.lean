module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def entry12JChunk0 : ZP:=[291,467,699,571,252,384,306,777,676,1319,1091,1663,1555,1468,1029,528,88,175,306,751,754,981,877,601,907,201,590,852,1300,1054,871,666,986,880,879,975,744,977,914,1347,905,1157,340,537,210,702,608,1003]
def entry12JChunk1 : ZP:=[541,325,143,126,644,793,1105,1081,677,1291,860,1097,539,392,527,944,1489,1691,1506,1551,1445,1527,1305,1320,988,799,321,694,702,1263,500,959,709,882,1379,866,1321,590,493]
def entry12Witness : Witness:=⟨[612,443,905],(entry12JChunk0++entry12JChunk1),4294967296⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem entry12Check : entry12Witness.check 1009 diagonal (matrixValue 1 2) ((code 1 2).substitute input)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
