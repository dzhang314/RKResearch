module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAZeroChecked

@[expose] public section

/-! Assemble the signed first cross coordinate from three
future limb checks and the already checked zero limb. The
quartic radical relation and time quotient are kept separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0CrossALimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=
  quadraticR0CrossLimbCheck base
    quadraticW0C1MassTape quadraticW0C2ClockRemainder
    quadraticW0C1ClockTape quadraticW0C2MassRemainder rem high j

def quadraticW0R0CrossATape (r1 r2 r3 : ZP) : QuadraticTimeTapes :=
  ![quadraticW0R0CrossAZeroRemainder,r1,r2,r3]

theorem quadratic_w0_r0_cross_a_read_of_rest {R : Type*} [CommRing R]
    (t z : R) (hz : z^4=10*z^2-1) (nil : t^33=0)
    (b1 b2 b3 : ℕ) (r1 r2 r3 h1 h2 h3 : ZP)
    (hOne : quadraticW0R0CrossALimbCheck 1 b1 r1 h1=true)
    (hTwo : quadraticW0R0CrossALimbCheck 2 b2 r2 h2=true)
    (hThree : quadraticW0R0CrossALimbCheck 3 b3 r3 h3=true) :
    quadraticTapeRead t z (quadraticW0R0CrossATape r1 r2 r3)=
      quadraticTapeRead t z quadraticW0C1MassTape*quadraticTapeRead t z quadraticW0C2ClockRemainder-
        quadraticTapeRead t z quadraticW0C1ClockTape*quadraticTapeRead t z quadraticW0C2MassRemainder := by
  have e0:=quadratic_w0_r0_cross_a_zero_read t nil
  have e1:=quadratic_r0_cross_limb_read t b1
    quadraticW0C1MassTape quadraticW0C2ClockRemainder
    quadraticW0C1ClockTape quadraticW0C2MassRemainder r1 h1 1 nil hOne
  have e2:=quadratic_r0_cross_limb_read t b2
    quadraticW0C1MassTape quadraticW0C2ClockRemainder
    quadraticW0C1ClockTape quadraticW0C2MassRemainder r2 h2 2 nil hTwo
  have e3:=quadratic_r0_cross_limb_read t b3
    quadraticW0C1MassTape quadraticW0C2ClockRemainder
    quadraticW0C1ClockTape quadraticW0C2MassRemainder r3 h3 3 nil hThree
  have read:=quadratic_r0_cross_radical_read t z hz
    quadraticW0C1MassTape quadraticW0C2ClockRemainder
    quadraticW0C1ClockTape quadraticW0C2MassRemainder
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,e0,e1,e2,e3] at read
  exact read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
