module

public import RKCert.ReviewedNative.SDIRK8SinglePaidOneData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes VerticalNodes CubicReads DepthEight.Accelerated
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1500000 in
theorem readOneRearHop10 (g v a : K) :
    litCell false g (v*g) g a .hop true false =
      Bivariate.value g v (dataOne .hop true false false) +
      a * Bivariate.value g v (dataOne .hop true false true) := by
  norm_num [litCell,signCell,kindWord,orientedTable,table,regular,frontVertical,rearVertical,
    Hybrid.value,trace,oneRead,signedOnly,frontList,rearList,frontMark,dualMark,twiceHop,
    slope,feedCoefficient,model,dataOne,Bivariate.value,Packing.read,eval]
  ring

set_option maxHeartbeats 1500000 in
theorem readOneRearHop11 (g v a : K) :
    litCell false g (v*g) g a .hop true true =
      Bivariate.value g v (dataOne .hop true true false) +
      a * Bivariate.value g v (dataOne .hop true true true) := by
  norm_num [litCell,signCell,kindWord,orientedTable,table,regular,frontVertical,rearVertical,
    Hybrid.value,trace,oneRead,signedOnly,frontList,rearList,frontMark,dualMark,twiceHop,
    slope,feedCoefficient,model,dataOne,Bivariate.value,Packing.read,eval]
  ring


end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
