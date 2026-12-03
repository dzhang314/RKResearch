module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalSexticCircuit
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneFrontHop0
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneFrontHop1
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneFrontMass0
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneFrontMass1
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneFrontClock0
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneFrontClock1
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneRearHop0
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneRearHop1
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneRearMass0
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneRearMass1
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneRearClock0
public import RKCert.ReviewedNative.SDIRK8SinglePaidOneRearClock1

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes VerticalNodes CubicReads DepthEight.Accelerated
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

theorem tableOneFront (g v a : K) :
    litCell true g g (v*g) a = modelTable dataOne g v a := by
  funext k i j
  cases k <;> cases i <;> cases j
  · exact readOneFrontHop00 g v a
  · exact readOneFrontHop01 g v a
  · exact readOneFrontHop10 g v a
  · exact readOneFrontHop11 g v a
  · exact readOneFrontMass00 g v a
  · exact readOneFrontMass01 g v a
  · exact readOneFrontMass10 g v a
  · exact readOneFrontMass11 g v a
  · exact readOneFrontClock00 g v a
  · exact readOneFrontClock01 g v a
  · exact readOneFrontClock10 g v a
  · exact readOneFrontClock11 g v a

theorem tableOneRear (g v a : K) :
    litCell false g (v*g) g a = modelTable dataOne g v a := by
  funext k i j
  cases k <;> cases i <;> cases j
  · exact readOneRearHop00 g v a
  · exact readOneRearHop01 g v a
  · exact readOneRearHop10 g v a
  · exact readOneRearHop11 g v a
  · exact readOneRearMass00 g v a
  · exact readOneRearMass01 g v a
  · exact readOneRearMass10 g v a
  · exact readOneRearMass11 g v a
  · exact readOneRearClock00 g v a
  · exact readOneRearClock01 g v a
  · exact readOneRearClock10 g v a
  · exact readOneRearClock11 g v a


end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
