module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def dot03JChunk0 : ZP:=[0,0,624,1000,1285,1085,1625,1704,2167,1331,1739,1853,563,1364,1956,1808,2022,1678,1606,1950,1724,518,1887,1683,1935,1615,904,1500,1212,1793,1865,2292,1039,1562,2058,2358,1433,1417,1136,915,1788,1636,1934,1238,985,1181,873,2005]
def dot03JChunk1 : ZP:=[1013,2187,993,1655,1037,1550,1754,1348,1297,1636,1796,2334,1546,1481,1602,2223,1804,2509,1933,311,1207,1804,1623,1291,1251,750,2058,1631,1691,1492,1798,1997,1455,1518,1804,1558,874,1671,1009,526]
def dot03Witness : Witness:=⟨[0,0,79,136],(dot03JChunk0++dot03JChunk1),268435456⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot03Check : dot03Witness.check 1009 diagonal [] (productExpr matrixValue inverseValue 0 3)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
