module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBOneChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The exact cyclic B cross read uses the already checked
radical limb one, plus three separately supplied carry checks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0R0CrossBTape (r0 r2 r3 : ZP) : QuadraticTimeTapes :=
  ![r0,quadraticW0R0CrossBOneRemainder,r2,r3]

theorem quadratic_w0_r0_cross_b_read_of_rest {R : Type*} [CommRing R]
    (t z : R) (hz : z^4=10*z^2-1) (nil : t^33=0)
    (b0 b2 b3 : ℕ) (r0 r2 r3 h0 h2 h3 : ZP)
    (hZero : quadraticW0R0CrossBLimbCheck 0 b0 r0 h0=true)
    (hTwo : quadraticW0R0CrossBLimbCheck 2 b2 r2 h2=true)
    (hThree : quadraticW0R0CrossBLimbCheck 3 b3 r3 h3=true) :
    quadraticTapeRead t z (quadraticW0R0CrossBTape r0 r2 r3)=
      (quadraticW0R0Column1 t z).c*(quadraticW0R0Column2 t z).a-
        (quadraticW0R0Column1 t z).a*(quadraticW0R0Column2 t z).c := by
  refine quadratic_w0_r0_cross_b_read_of_checks t z hz nil
    ![b0,quadraticW0R0CrossBOneBase,b2,b3] (quadraticW0R0CrossBTape r0 r2 r3)
    ![h0,quadraticW0R0CrossBOneCarry,h2,h3] ?_
  intro i
  fin_cases i
  · exact hZero
  · exact quadratic_w0_r0_cross_b_one_checked
  · exact hTwo
  · exact hThree

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
