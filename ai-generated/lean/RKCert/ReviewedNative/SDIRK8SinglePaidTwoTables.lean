module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalSexticCircuit
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoFrontHop0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoFrontHop1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoFrontMass0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoFrontMass1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoFrontClock0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoFrontClock1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearHop0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearHop1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearMass0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearMass1
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearClock0
public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoRearClock1

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes VerticalNodes CubicReads DepthEight.Accelerated
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

theorem tableTwoFront (g v a : K) :
    litCell true g (2*g) (v*g) a = modelTable dataTwo g v a := by
  funext k i j
  cases k <;> cases i <;> cases j
  · exact readTwoFrontHop00 g v a
  · exact readTwoFrontHop01 g v a
  · exact readTwoFrontHop10 g v a
  · exact readTwoFrontHop11 g v a
  · exact readTwoFrontMass00 g v a
  · exact readTwoFrontMass01 g v a
  · exact readTwoFrontMass10 g v a
  · exact readTwoFrontMass11 g v a
  · exact readTwoFrontClock00 g v a
  · exact readTwoFrontClock01 g v a
  · exact readTwoFrontClock10 g v a
  · exact readTwoFrontClock11 g v a

theorem tableTwoRear (g v a : K) :
    litCell false g (v*g) (2*g) a = modelTable dataTwo g v a := by
  funext k i j
  cases k <;> cases i <;> cases j
  · exact readTwoRearHop00 g v a
  · exact readTwoRearHop01 g v a
  · exact readTwoRearHop10 g v a
  · exact readTwoRearHop11 g v a
  · exact readTwoRearMass00 g v a
  · exact readTwoRearMass01 g v a
  · exact readTwoRearMass10 g v a
  · exact readTwoRearMass11 g v a
  · exact readTwoRearClock00 g v a
  · exact readTwoRearClock01 g v a
  · exact readTwoRearClock10 g v a
  · exact readTwoRearClock11 g v a


end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
