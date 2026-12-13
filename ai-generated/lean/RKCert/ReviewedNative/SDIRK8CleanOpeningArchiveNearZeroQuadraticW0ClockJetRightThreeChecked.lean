module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTailData

@[expose] public section

/-! One closed clock-jet right-factor comparison, radical limb 3. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_clock_jet_right_three_lengths :
    quadraticW0ClockJetRightThreeRemainder.length=21 ∧ quadraticW0ClockJetRightThreeCarry.length=18 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_clock_jet_right_three_checked :
    quadraticW0ClockJetRightTailCheck 2 quadraticW0ClockJetRightOneBase
      quadraticW0ClockJetRightThreeRemainder quadraticW0ClockJetRightThreeCarry=true := by
  decide

theorem quadratic_w0_clock_jet_right_three_read {R : Type*} [CommRing R] (t : R) (nil : t^21=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 3)=
      IntegerPolyRootReplay.eval quadraticW0ClockJetRightThreeRemainder t :=
  quadratic_w0_clock_jet_right_tail_carry t 2 quadraticW0ClockJetRightOneBase
    quadraticW0ClockJetRightThreeRemainder quadraticW0ClockJetRightThreeCarry nil
    quadratic_w0_clock_jet_right_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
