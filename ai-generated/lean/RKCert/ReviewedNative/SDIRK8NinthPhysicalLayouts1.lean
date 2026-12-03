module

public import RKCert.ReviewedNative.SDIRK8NinthScheduledInputs
public import RKCert.ReviewedNative.SDIRK8NinthChamber18
public import RKCert.ReviewedNative.SDIRK8NinthChamber19
public import RKCert.ReviewedNative.SDIRK8NinthChamber20
public import RKCert.ReviewedNative.SDIRK8NinthChamber21
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalWords2
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalWords3

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem layout12 : Rejected K 1 2 := by
  intro g clock root paid
  apply chamber18 g clock root
  · exact bridgee2p4 g clock (paid e2p4 3 (by decide))
  · exact bridgee2p45 g clock (paid e2p45 3 (by decide))
  · exact bridgee2p46 g clock (paid e2p46 3 (by decide))
  · exact bridgee2p56 g clock (paid e2p56 3 (by decide))
  · exact bridgee23p5 g clock (paid e23p5 4 (by decide))
  · exact bridgee24p6 g clock (paid e24p6 5 (by decide))
  · exact bridgee3p5 g clock (paid e3p5 4 (by decide))
  · exact bridgee4p6 g clock (paid e4p6 5 (by decide))

theorem layout13 : Rejected K 1 3 := by
  intro g clock root paid
  apply chamber21 g clock root
  · exact bridgee2p5 g clock (paid e2p5 4 (by decide))
  · exact bridgee2p56 g clock (paid e2p56 4 (by decide))
  · exact bridgee2p6 g clock (paid e2p6 4 (by decide))
  · exact bridgee23p5 g clock (paid e23p5 4 (by decide))
  · exact bridgee23p6 g clock (paid e23p6 4 (by decide))
  · exact bridgee3p5 g clock (paid e3p5 4 (by decide))
  · exact bridgee3p56 g clock (paid e3p56 4 (by decide))
  · exact bridgee3p6 g clock (paid e3p6 4 (by decide))

theorem layout14 : Rejected K 1 4 := by
  intro g clock root paid
  apply chamber20 g clock root
  · exact bridgee2p4 g clock (paid e2p4 3 (by decide))
  · exact bridgee2p46 g clock (paid e2p46 3 (by decide))
  · exact bridgee23p6 g clock (paid e23p6 5 (by decide))
  · exact bridgee24p6 g clock (paid e24p6 5 (by decide))
  · exact bridgee3p6 g clock (paid e3p6 5 (by decide))
  · exact bridgee4p6 g clock (paid e4p6 5 (by decide))

theorem layout15 : Rejected K 1 5 := by
  intro g clock root paid
  apply chamber19 g clock root
  · exact bridgee2p4 g clock (paid e2p4 3 (by decide))
  · exact bridgee2p45 g clock (paid e2p45 3 (by decide))
  · exact bridgee2p46 g clock (paid e2p46 3 (by decide))
  · exact bridgee2p5 g clock (paid e2p5 3 (by decide))
  · exact bridgee2p56 g clock (paid e2p56 3 (by decide))
  · exact bridgee2p6 g clock (paid e2p6 3 (by decide))
  · exact bridgee23p5 g clock (paid e23p5 4 (by decide))
  · exact bridgee3p5 g clock (paid e3p5 4 (by decide))

theorem layout16 : Rejected K 1 6 := by
  intro g clock root paid
  apply chamber18 g clock root
  · exact bridgee2p4 g clock (paid e2p4 3 (by decide))
  · exact bridgee2p45 g clock (paid e2p45 3 (by decide))
  · exact bridgee2p46 g clock (paid e2p46 3 (by decide))
  · exact bridgee2p56 g clock (paid e2p56 3 (by decide))
  · exact bridgee23p5 g clock (paid e23p5 4 (by decide))
  · exact bridgee24p6 g clock (paid e24p6 5 (by decide))
  · exact bridgee3p5 g clock (paid e3p5 4 (by decide))
  · exact bridgee4p6 g clock (paid e4p6 5 (by decide))

end RKResearch.Certified.Graded.IntegralWord.LocalRead
