module

public import RKCert.ReviewedNative.SDIRK8GuardedOneLateData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.VerticalSexticProjection.One
open ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.LateRows
local notation "val" => IntegerPolyRootReplay.eval

def hvArgs : Fin 3→ZP:=![rRes,RegularRows.slopeRes,RegularRows.feedRes]
def hvW : Witness:=⟨[3,95,361,292,728,708,197,438,269,263,877,201,598,830,482,92,502,824,999,207,518,871,84,82,764,844,304,591,708,526,514,292,230,899,862,33,147,436,579,914,197,139,993,888,324,9,530,400,206,748,447,641,199,722,768,1002,541,34,49,785,657,264,276,286,589,97,1006,669,990,79,874,263,933,456,525,739,697,737,846,435,457,398,915,200,823,215,951,621,71,596,561,596,617,359,171],[-93,-467,-1381,-1858,-806,14,-311,-157,482,225,524,-1459,197,345,275,-798,-427,-1100,-1014,-483,1021,590,-1797,-2156,-1500,-1041,-1581,-110,-713,-494,-1102,-1889,-412,237,806,362,568,315,-1578,1399,1241,1020,-804,-332,-356,1,1738,919,-220,747,107,1130,874,1652,951,-921,528,-80,1028,863,3297,2069,-554,-99,-1877,-2280,1214,791,-3344,-1858,1453,1070,2140,-2203,812,174,-4291,-1012,875,-3298,-2046,971,-1259,-571,-3860,706,1216,1966,-591,-1131,-1426,-1621,2641,819,900,1299,-1622,955,2081,4523,938,1740,3731,1114,-1778,378,2021,-1629,395,-1038,-499,113,-706,2573,1440,-1561,-311,695,2005,1952,957,763,1537,2073,1037,1380,-1341,-410,-1807,1596,-173,-2749,-978,-4,2333,1931,-1032,2435,-992,1809,-1961,286,-935,-1726,-552,-1915,-20,-2832,1082,16,-650,-879,-2362,1517,-687,741,-1243,-1082,-313,792,2212,87,851,-1677,1401,1645,1362,2091,-812,70,-403,3610,2197,1347,-300,273,831,2418,817,277,-449,-326,366,149,-450,-185,344,-385,-87,-294,-317],17179869184⟩
set_option maxRecDepth 24576 in
set_option maxHeartbeats 4000000 in
theorem hvCheck : hvW.check 1009 diagonal hvRes (hvN.substitute hvArgs)=true:=by decide
theorem hvValue {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
    (B : Context 1009 diagonal f q) (y : Fin 3→K)
    (hy : ∀i,Presented f q (y i) (val (hvArgs i) B.residue)) :
    Presented f q (hvN.value y) (val hvRes B.residue):=
  polynomial_gate B.residue B.characteristic B.vanishes y hvArgs hy hvN hvW hvCheck

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
