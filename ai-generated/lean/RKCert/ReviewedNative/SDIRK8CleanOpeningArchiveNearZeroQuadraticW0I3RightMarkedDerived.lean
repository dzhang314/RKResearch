module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightXChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectMarkedBridge
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Consequence of the physical right x and the exact original marked
identity. Not an independent numerical marked-arm replay. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open GradedPathHeight.MiddlePencil (colCross)

theorem actual_quadratic_W0_I3_right_marked_derived {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    (X:K[X])^17∣4*S*colCross (archiveCofactorTable X u v q [none])
      (archiveCofactorTable X u v q [some 0])-4*X*quadraticW0I3RightXRead X (C (a+b)) := by
  let g : K[X]:=X
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let p:=quadraticI3ShortDeck u v q 4
  let r:=quadraticW0I3RightXRead g (C (a+b))
  let M:=colCross (archiveCofactorTable g u v q [none]) (archiveCofactorTable g u v q [some 0])
  have hq:=actual_quadratic_W0_short_input_zeros a b ha hb
  have hx : p.x=(1-4*g)*p.z+g*quadraticI3LeftDefectCore g v u (q 0) (q 1).divX :=
    quadratic_I3_short_right_x_from_z u v q hq.1
  have hM : M=g*((1-4*g)*p.z+g*quadraticI3LeftDefectCore g v u (q 0) (q 1).divX) :=
    quadratic_I3_right_marked_two_shifts u v q hq.1 hq.2
  have eq : M=g*p.x := by rw [hM,hx]
  have fit : g^16∣S*p.x-r := actual_quadratic_W0_I3_right_x_checked a b ha hb
  have shifted : g^17∣g*(S*p.x-r) := by
    rw [show g^17=g*g^16 from pow_succ' g 16]
    exact mul_dvd_mul_left g fit
  change g^17∣4*S*M-4*g*r
  rw [show 4*S*M-4*g*r=4*(g*(S*p.x-r)) by rw [eq]; ring]
  exact dvd_mul_of_dvd_right shifted 4

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
