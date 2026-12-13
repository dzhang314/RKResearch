module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectMarkedBridge
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedChecked
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Conditional physical defect read from the literal marked width-17 check and the completed right mass coordinate. Strip the two X factors only in the original polynomial domain. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open GradedPathHeight.MiddlePencil (colCross)

theorem actual_quadratic_W0_I3_right_defect_of_marked_fit {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (F : K[X])
    (marked : let u:=C (1+a)
      let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      let q:=quadraticW0StrippedPolynomial a b ha hb
      let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
      let P:=quadraticTapeRead X (C (a+b)) quadraticW0I3RightMassCheckedTape
      (X:K[X])^17∣4*S*colCross (archiveCofactorTable X u v q [none])
        (archiveCofactorTable X u v q [some 0])-4*X*((1-4*X)*P+X*F)) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^15∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      quadraticI3LeftDefectCore X v u (q 0) (q 1).divX-F := by
  let g : K[X]:=X
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let P:=quadraticTapeRead X (C (a+b)) quadraticW0I3RightMassCheckedTape
  let p:= (quadraticI3ShortDeck u v q 4).z
  let f:=quadraticI3LeftDefectCore g v u (q 0) (q 1).divX
  let Rm:=colCross (archiveCofactorTable g u v q [none]) (archiveCofactorTable g u v q [some 0])
  have inputs:=actual_quadratic_W0_short_input_zeros a b ha hb
  have eq : Rm=g*((1-4*g)*p+g*f) := quadratic_I3_right_marked_two_shifts u v q inputs.1 inputs.2
  have mass : g^16∣S*p-P := actual_quadratic_W0_I3_right_z_checked a b ha hb
  have hm : g^17∣4*g*(1-4*g)*(S*p-P) := by
    rw [show (g^17)=g*g^16 from pow_succ' g 16,
      show 4*g*(1-4*g)*(S*p-P)=g*((4*(1-4*g))*(S*p-P)) by ring]
    exact mul_dvd_mul_left g (dvd_mul_of_dvd_right mass _)
  have hM : g^17∣4*S*Rm-4*g*((1-4*g)*P+g*F) := marked
  have h:=dvd_sub hM hm
  rw [show 4*S*Rm-4*g*((1-4*g)*P+g*F)-4*g*(1-4*g)*(S*p-P)=4*(g^2*(S*f-F)) by rw [eq]; ring] at h
  have unit : IsUnit (4:K[X]) := by
    rw [show (4:K[X])=C (4:K) from (map_ofNat (C:K→+*K[X]) 4).symm]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have shifted : g^17∣g^2*(S*f-F) := (unit.dvd_mul_left).mp h
  rw [show (g^17)=g^2*g^15 from pow_add g 2 15] at shifted
  have nz : g^2≠0 := pow_ne_zero _ X_ne_zero
  exact (mul_dvd_mul_iff_left nz).mp shifted

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
