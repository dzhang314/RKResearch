module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotOneChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Bare scaled determinant tape, using the paid radical limb
one and three separately supplied carry checks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0DotTape (r0 r2 r3 : ZP) : QuadraticTimeTapes :=
  ![r0,quadraticW0R0DotOneRemainder,r2,r3]

theorem quadratic_w0_r0_dot_det_read_of_rest {R : Type*} [CommRing R]
    (t z : R) (hz : z^4=10*z^2-1) (nil : t^33=0)
    (b0 b2 b3 : ℕ) (r0 r2 r3 h0 h2 h3 : ZP)
    (hZero : quadraticW0R0DotLimbCheck 0 b0 r0 h0=true)
    (hTwo : quadraticW0R0DotLimbCheck 2 b2 r2 h2=true)
    (hThree : quadraticW0R0DotLimbCheck 3 b3 r3 h3=true) :
    quadraticW0R0TapeDet t z=quadraticTapeRead t z (quadraticW0R0DotTape r0 r2 r3) := by
  refine quadratic_w0_r0_dot_det_read_of_checks t z hz nil
    ![b0,quadraticW0R0DotOneBase,b2,b3] (quadraticW0R0DotTape r0 r2 r3)
    ![h0,quadraticW0R0DotOneCarry,h2,h3] ?_
  intro j
  fin_cases j
  · exact hZero
  · exact quadratic_w0_r0_dot_one_checked
  · exact hTwo
  · exact hThree

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
