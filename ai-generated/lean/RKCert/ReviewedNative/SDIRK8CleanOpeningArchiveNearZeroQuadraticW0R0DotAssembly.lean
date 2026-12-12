module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCChecked
import Mathlib.Tactic.Ring

@[expose] public section

/-! Actual cyclic A, B, C dotted with the corresponding third
column coordinates. No outside scalar or target input occurs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open IntegerPolyRootReplay (ZP)

def quadraticW0R0DotLeft : Fin 3→QuadraticTimeTapes :=
  ![quadraticW0R0CrossACheckedTape,quadraticW0R0CrossBCheckedTape,quadraticW0R0CrossCCheckedTape]

def quadraticW0R0DotRight : Fin 3→QuadraticTimeTapes :=
  ![quadraticW0C3StrictRemainder,quadraticW0C3MassRemainder,quadraticW0C3ClockRemainder]

def quadraticW0R0DotLimbCheck (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=
  quadraticR0DotLimbCheck quadraticW0R0DotLeft quadraticW0R0DotRight j base rem high

variable {R : Type*} [CommRing R]

private theorem det_as_cyclic_dot (p q r : Segre.Col R) :
    Segre.det p q r=
      (p.b*q.c-p.c*q.b)*r.a+(p.c*q.a-p.a*q.c)*r.b+(p.a*q.b-p.b*q.a)*r.c := by
  simp only [Segre.det]
  ring

theorem quadratic_w0_r0_dot_literal (t z : R) (hz : z^4=10*z^2-1) (nil : t^33=0) :
    quadraticTapeRead t z (quadraticW0R0DotLeft 0)*quadraticTapeRead t z (quadraticW0R0DotRight 0)+
      quadraticTapeRead t z (quadraticW0R0DotLeft 1)*quadraticTapeRead t z (quadraticW0R0DotRight 1)+
      quadraticTapeRead t z (quadraticW0R0DotLeft 2)*quadraticTapeRead t z (quadraticW0R0DotRight 2)=
      quadraticW0R0TapeDet t z := by
  let p:=quadraticW0R0Column1 t z
  let q:=quadraticW0R0Column2 t z
  let r:=quadraticW0R0Column3 t z
  have ha : quadraticTapeRead t z quadraticW0R0CrossACheckedTape=p.b*q.c-p.c*q.b :=
    quadratic_w0_r0_cross_a_read t z hz nil
  have hb : quadraticTapeRead t z quadraticW0R0CrossBCheckedTape=p.c*q.a-p.a*q.c :=
    quadratic_w0_r0_cross_b_read t z hz nil
  have hc : quadraticTapeRead t z quadraticW0R0CrossCCheckedTape=p.a*q.b-p.b*q.a :=
    quadratic_w0_r0_cross_c_read t z hz nil
  change quadraticTapeRead t z quadraticW0R0CrossACheckedTape*r.a+
    quadraticTapeRead t z quadraticW0R0CrossBCheckedTape*r.b+
    quadraticTapeRead t z quadraticW0R0CrossCCheckedTape*r.c=Segre.det p q r
  rw [ha,hb,hc]
  exact (det_as_cyclic_dot p q r).symm

theorem quadratic_w0_r0_dot_det_read_of_checks (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^33=0)
    (base : Fin 4→ℕ) (rem high : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0R0DotLimbCheck j (base j) (rem j) (high j)=true) :
    quadraticW0R0TapeDet t z=quadraticTapeRead t z rem :=
  ((quadratic_r0_dot_read_of_limb_checks t z hz nil quadraticW0R0DotLeft quadraticW0R0DotRight
    base rem high checked).trans (quadratic_w0_r0_dot_literal t z hz nil)).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
