module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0TapeAssembly
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Conditional first-residual closure only. A later exact
determinant certificate must supply this displayed premise.
Only the mapped unit 8*d^13 is cancelled. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open VerticalHistorical (i38JetMk i38_jet_mk_eq_iff)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_r0_fit_of_scaled_target (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : let m:=i38JetMk K 32
      let d:=m (C (quadraticW0Den:K))
      let q:=quadraticW0StrippedPolynomial a b ha hb 0
      quadraticW0R0TapeDet (m X) (m (C (a+b)))=(8*d^13)*((m X)^3*m q)) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb 0
    (X:K[X])^33∣quadraticNormalizedResidual X u v 0-X^3*q := by
  let m:=i38JetMk K 32
  let t:=m X
  let z:=m (C (a+b))
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let d:=m (C (quadraticW0Den:K))
  let q:=quadraticW0StrippedPolynomial a b ha hb 0
  let f:=m.comp (C:K→+*K[X])
  have hd : (quadraticW0Den:K)≠0 := Nat.cast_ne_zero.mpr (by simp [quadraticW0Den])
  have hu : IsUnit (8*(quadraticW0Den:K)^13) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
  have hs : IsUnit (8*d^13) := by
    simpa only [f,d,RingHom.comp_apply,map_mul,map_pow,map_ofNat] using hu.map f
  have hread : quadraticW0R0TapeDet t z=
      (8*d^13)*quadraticNormalizedResidual t (m u) (m v) 0 :=
    actual_quadratic_W0_r0_scaled_read a b ha hb
  have hfit : quadraticW0R0TapeDet t z=(8*d^13)*(t^3*m q) := fit
  have h := hs.mul_left_cancel (hread.symm.trans hfit)
  change (X:K[X])^33∣quadraticNormalizedResidual X u v 0-X^3*q
  apply (i38_jet_mk_eq_iff (n:=32) (quadraticNormalizedResidual X u v 0) (X^3*q)).mp
  change m (quadraticNormalizedResidual X u v 0)=m (X^3*q)
  rw [quadratic_normalized_residual_map,map_mul,map_pow]
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
