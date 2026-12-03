module

public import RKCert.ReviewedNative.SDIRK8NinthScheduledInputs
public import RKCert.ReviewedNative.SDIRK8NinthChamber12
public import RKCert.ReviewedNative.SDIRK8NinthChamber14
public import RKCert.ReviewedNative.SDIRK8NinthChamber16
public import RKCert.ReviewedNative.SDIRK8NinthChamber17
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalWords0
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalWords1
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalWords3

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem layout21 : Rejected K 2 1 := by
  intro g clock root paid
  apply chamber12 g clock root
  · exact bridgee1p4 g clock (paid e1p4 3 (by decide))
  · exact bridgee1p45 g clock (paid e1p45 3 (by decide))
  · exact bridgee1p46 g clock (paid e1p46 3 (by decide))
  · exact bridgee1p56 g clock (paid e1p56 3 (by decide))
  · exact bridgee13p5 g clock (paid e13p5 4 (by decide))
  · exact bridgee14p6 g clock (paid e14p6 5 (by decide))
  · exact bridgee3p5 g clock (paid e3p5 4 (by decide))
  · exact bridgee4p6 g clock (paid e4p6 5 (by decide))

theorem layout23 : Rejected K 2 3 := by
  intro g clock root paid
  apply chamber17 g clock root
  · exact bridgee1p5 g clock (paid e1p5 4 (by decide))
  · exact bridgee1p56 g clock (paid e1p56 4 (by decide))
  · exact bridgee1p6 g clock (paid e1p6 4 (by decide))
  · exact bridgee13p5 g clock (paid e13p5 4 (by decide))
  · exact bridgee13p6 g clock (paid e13p6 4 (by decide))
  · exact bridgee3p5 g clock (paid e3p5 4 (by decide))
  · exact bridgee3p56 g clock (paid e3p56 4 (by decide))
  · exact bridgee3p6 g clock (paid e3p6 4 (by decide))

theorem layout24 : Rejected K 2 4 := by
  intro g clock root paid
  apply chamber16 g clock root
  · exact bridgee1p4 g clock (paid e1p4 3 (by decide))
  · exact bridgee1p46 g clock (paid e1p46 3 (by decide))
  · exact bridgee13p6 g clock (paid e13p6 5 (by decide))
  · exact bridgee14p6 g clock (paid e14p6 5 (by decide))
  · exact bridgee3p6 g clock (paid e3p6 5 (by decide))
  · exact bridgee4p6 g clock (paid e4p6 5 (by decide))

theorem layout25 : Rejected K 2 5 := by
  intro g clock root paid
  apply chamber14 g clock root
  · exact bridgee1p4 g clock (paid e1p4 3 (by decide))
  · exact bridgee1p45 g clock (paid e1p45 3 (by decide))
  · exact bridgee1p46 g clock (paid e1p46 3 (by decide))
  · exact bridgee1p5 g clock (paid e1p5 3 (by decide))
  · exact bridgee1p56 g clock (paid e1p56 3 (by decide))
  · exact bridgee1p6 g clock (paid e1p6 3 (by decide))
  · exact bridgee13p5 g clock (paid e13p5 4 (by decide))
  · exact bridgee3p5 g clock (paid e3p5 4 (by decide))

theorem layout26 : Rejected K 2 6 := by
  intro g clock root paid
  apply chamber12 g clock root
  · exact bridgee1p4 g clock (paid e1p4 3 (by decide))
  · exact bridgee1p45 g clock (paid e1p45 3 (by decide))
  · exact bridgee1p46 g clock (paid e1p46 3 (by decide))
  · exact bridgee1p56 g clock (paid e1p56 3 (by decide))
  · exact bridgee13p5 g clock (paid e13p5 4 (by decide))
  · exact bridgee14p6 g clock (paid e14p6 5 (by decide))
  · exact bridgee3p5 g clock (paid e3p5 4 (by decide))
  · exact bridgee4p6 g clock (paid e4p6 5 (by decide))

end RKResearch.Certified.Graded.IntegralWord.LocalRead
