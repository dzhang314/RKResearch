module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def dot01JChunk0 : ZP:=[0,0,864,2040,2394,1973,1686,1996,1838,1944,1932,1561,1995,2688,2155,1656,1453,1217,1692,1404,1890,2102,1617,1791,2406,1639,1390,1231,1604,2258,1898,2584,2290,2452,1554,1822,597,2704,1333,2163,2116,1919,1779,2072,1508,2120,1992,1606]
def dot01JChunk1 : ZP:=[1709,1155,2237,1364,907,1096,1927,2649,1635,2733,1739,1534,1022,1339,1927,1787,654,1893,1359,2118,843,2261,1422,2005,3084,1521,2043,1822,2066,1079,1172,1425,1329,629,1156,940,2142,1249,1885,700]
def dot01Witness : Witness:=⟨[0,0,573],(dot01JChunk0++dot01JChunk1),536870912⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem dot01Check : dot01Witness.check 1009 diagonal [] (productExpr matrixValue inverseValue 0 1)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
