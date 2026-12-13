module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTailData

@[expose] public section

/-! One closed clock-jet right-factor comparison, radical limb 0. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_clock_jet_right_zero_lengths :
    quadraticW0ClockJetRightZeroRemainder.length=21 ∧ quadraticW0ClockJetRightZeroCarry.length=18 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_clock_jet_right_zero_checked :
    quadraticW0ClockJetRightTailCheck 0 quadraticW0ClockJetRightOneBase
      quadraticW0ClockJetRightZeroRemainder quadraticW0ClockJetRightZeroCarry=true := by
  decide

theorem quadratic_w0_clock_jet_right_zero_read {R : Type*} [CommRing R] (t : R) (nil : t^21=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 0)=
      IntegerPolyRootReplay.eval quadraticW0ClockJetRightZeroRemainder t :=
  quadratic_w0_clock_jet_right_tail_carry t 0 quadraticW0ClockJetRightOneBase
    quadraticW0ClockJetRightZeroRemainder quadraticW0ClockJetRightZeroCarry nil
    quadratic_w0_clock_jet_right_zero_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
