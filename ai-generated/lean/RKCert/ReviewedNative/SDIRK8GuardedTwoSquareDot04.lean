module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def dot04JChunk0 : ZP:=[0,0,288,1080,1413,1632,1235,1138,1659,2399,1663,1139,1818,2644,1510,1292,2049,648,2002,1193,1337,1339,2282,1858,1569,1892,1965,1963,2511,1987,1861,2038,2765,1266,988,1185,1220,1985,2408,2566,1967,2334,1727,2083,1508,1607,1101,1631]
def dot04JChunk1 : ZP:=[1791,807,1995,1934,1322,1778,1243,1871,1998,2055,1707,2349,2356,1451,461,1927,903,1009,1789,1716,2710,2297,2593,2490,1087,1537,1349,1067,538,2570,1804,1054,1359,1166,1413,2321,2751,2416,1531,727]
def dot04Witness : Witness:=⟨[0,0,135,555],(dot04JChunk0++dot04JChunk1),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot04Check : dot04Witness.check 1009 diagonal [] (productExpr matrixValue inverseValue 0 4)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
