module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixDefectChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightMassDefect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3ShortCut
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Both paid right tapes give the literal short position 4 x. There is
no new coefficient computation or independent marked trace check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial

def quadraticW0I3RightXRead {R : Type*} [CommRing R] (t z : R) : R :=
    (1-4*t)*quadraticTapeRead t z quadraticW0I3RightMassCheckedTape+
      t*quadraticTapeRead t z quadraticW0I3RightDefectPremixFinalTape

theorem quadratic_I3_short_right_x_from_z {K : Type*} [CommRing K]
    (u v : K[X]) (q : Fin 4→K[X]) (hq : (q 1).coeff 0=0) :
    (quadraticI3ShortDeck u v q 4).x=(1-4*(X:K[X]))*(quadraticI3ShortDeck u v q 4).z+
      X*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX := by
  obtain ⟨hz,hx⟩:=quadratic_I3_short_right_mass_defect u v q hq
  change (quadraticI3ShortDeck u v q 4).z=quadraticI3LeftMassCore X v u (q 0) (q 1).divX at hz
  rw [hz]
  exact hx

theorem actual_quadratic_W0_I3_right_x_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    (X:K[X])^16∣S*(quadraticI3ShortDeck u v q 4).x-quadraticW0I3RightXRead X (C (a+b)) := by
  let g : K[X]:=X
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let p:=quadraticI3ShortDeck u v q 4
  let f:=quadraticI3LeftDefectCore g v u (q 0) (q 1).divX
  let P:=quadraticTapeRead g (C (a+b)) quadraticW0I3RightMassCheckedTape
  let F:=quadraticTapeRead g (C (a+b)) quadraticW0I3RightDefectPremixFinalTape
  have hz : g^16∣S*p.z-P := actual_quadratic_W0_I3_right_z_checked a b ha hb
  have hf : g^15∣S*f-F := actual_quadratic_W0_I3_right_defect_checked a b ha hb
  have hs : g^16∣g*(S*f-F) := by
    rw [show g^16=g*g^15 from pow_succ' g 15]
    exact mul_dvd_mul_left g hf
  have hx : p.x=(1-4*g)*p.z+g*f :=
    quadratic_I3_short_right_x_from_z u v q (actual_quadratic_W0_short_input_zeros a b ha hb).1
  change g^16∣S*p.x-((1-4*g)*P+g*F)
  rw [show S*p.x-((1-4*g)*P+g*F)=(1-4*g)*(S*p.z-P)+g*(S*f-F) by rw [hx]; ring]
  exact dvd_add (dvd_mul_of_dvd_right hz _) hs

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
