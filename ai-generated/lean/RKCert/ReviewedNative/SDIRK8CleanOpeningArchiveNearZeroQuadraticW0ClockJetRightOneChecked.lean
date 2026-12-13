module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightOneData

@[expose] public section

/-! One selected reduction of the literal right factor in the
clock-jet integer model. No other limb or terminal zero is tested. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_clock_jet_right_one_lengths :
    quadraticW0ClockJetRightOneRemainder.length=21 ∧ quadraticW0ClockJetRightOneCarry.length=18 :=
  ⟨rfl,rfl⟩

theorem quadratic_w0_clock_jet_right_one_checked :
    quadraticW0ClockJetRightOneCheck quadraticW0ClockJetRightOneBase
      quadraticW0ClockJetRightOneRemainder quadraticW0ClockJetRightOneCarry=true := by
  decide

theorem quadratic_w0_clock_jet_right_one_read {R : Type*} [CommRing R] (t : R) (nil : t^21=0) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 1)=
      IntegerPolyRootReplay.eval quadraticW0ClockJetRightOneRemainder t :=
  quadratic_w0_clock_jet_right_one_carry t quadraticW0ClockJetRightOneBase
    quadraticW0ClockJetRightOneRemainder quadraticW0ClockJetRightOneCarry nil
    quadratic_w0_clock_jet_right_one_checked

theorem quadratic_w0_clock_jet_right_one_model :
    let t:=quadraticI3FinalIntTime 20
    let z:=quadraticI3FinalIntRad 20
    (quadraticW0Den:QuadraticI3FinalIntJet 20)*(quadraticW0I3IncidenceOpeningQ 21 t z 2)-
      quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)*
        (quadraticW0I3IncidenceOpeningQ 21 t z 0)=
      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 0)+
      IntegerPolyRootReplay.eval quadraticW0ClockJetRightOneRemainder t*z+
      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 2)*z^2+
      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 3)*z^3 := by
  let t:=quadraticI3FinalIntTime 20
  let z:=quadraticI3FinalIntRad 20
  have h:=quadratic_w0_clock_jet_right_factor_read t z quadratic_w0_clock_jet_int_radical
  rw [quadratic_w0_clock_jet_right_one_read t quadratic_w0_clock_jet_int_time_nil] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
