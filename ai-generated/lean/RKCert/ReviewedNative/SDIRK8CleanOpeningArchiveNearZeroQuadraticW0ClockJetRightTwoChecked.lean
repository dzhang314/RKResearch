module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTailData

@[expose] public section

/-! One closed clock-jet right-factor comparison, radical limb 2. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_clock_jet_right_two_lengths :
    quadraticW0ClockJetRightTwoRemainder.length=21 ∧ quadraticW0ClockJetRightTwoCarry.length=18 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_clock_jet_right_two_checked :
    quadraticW0ClockJetRightTailCheck 1 quadraticW0ClockJetRightOneBase
      quadraticW0ClockJetRightTwoRemainder quadraticW0ClockJetRightTwoCarry=true := by
  decide

theorem quadratic_w0_clock_jet_right_two_read {R : Type*} [CommRing R] (t : R) (nil : t^21=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 2)=
      IntegerPolyRootReplay.eval quadraticW0ClockJetRightTwoRemainder t :=
  quadratic_w0_clock_jet_right_tail_carry t 1 quadraticW0ClockJetRightOneBase
    quadraticW0ClockJetRightTwoRemainder quadraticW0ClockJetRightTwoCarry nil
    quadratic_w0_clock_jet_right_two_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
