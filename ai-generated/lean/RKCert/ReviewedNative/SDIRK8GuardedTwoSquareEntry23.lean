module

public import RKCert.ReviewedNative.SDIRK8GuardedTwoSquareData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded GuardedSquare
open Graded.VerticalSexticProjection.Two

def entry23QChunk0 : ZP:=[236,529,398,61,396,742,56,404,261,765,742,570,491,753,54,105,634,768,533,128,533,6,12,1004,306,310,366,887,455,294,374,656,241,982,601,845,654,487,335,135,589,668,589,772,119,300,237,791]
def entry23QChunk1 : ZP:=[565,837,373,406,62,819,409,154,802,523,718,694,621,345,641,547,891,385,787,299,238,380,879,499,771,878,863,702,141,456,797,495,468,119,826,485,79]
def entry23JChunk0 : ZP:=[112,350,419,137,150,212,226,-8,-263,104,283,-61,476,-236,29,-348,-756,-363,-196,-993,-64,-1393,-2169,-1030,-1864,-2702,-1900,-2265,-961,-881,-2230,-2190,-1512,-2673,-2281,-2297,-1897,-2995,-1958,-2366,-2047,-2912,-1020,-2034,-1440,-3165,-2131,-3960]
def entry23JChunk1 : ZP:=[-3767,-4980,-3992,-5136,-4877,-4616,-3305,-4465,-4227,-5052,-5566,-4420,-5154,-6638,-3502,-5605,-4898,-4124,-5037,-4111,-1443,-3871,-1743,-3577,-2240,-2780,-3536,-1726,-2873,-4132,-4146,-4367,-920,-1979,-2134,-2731,-2564,-3102,-2062,-5132,-4247,-3462,-4631,-3608,-2234,-2765,-2245,-3317]
def entry23JChunk2 : ZP:=[-5047,-2279,-3460,-3359,-1997,-1897,-2609,-2979,295,-440,-2006,-1511,-1218,-1588,-314,-977,-1383,-1657,-1942,-1820,538,-882,19,-998,-1363,-1757,-931,-1697,-611,-192,-766,1064,-315,-1191,1415,1048,-536,1543,940,2079,368,2491,1356,2383,2815,2170,1735,1863]
def entry23JChunk3 : ZP:=[1565,1353,1915,2181,2197,1433,255,285,14,391,975,-102,-151,188,-648,-1262,-407,-394,-108,-761,13,-339,-613,-343,-100]
def entry23Witness : Witness:=⟨(entry23QChunk0++entry23QChunk1),(entry23JChunk0++entry23JChunk1++entry23JChunk2++entry23JChunk3),4294967296⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem entry23Check : entry23Witness.check 1009 diagonal (matrixValue 2 3) ((code 2 3).substitute input)=true:=by decide

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.GuardedInverse
