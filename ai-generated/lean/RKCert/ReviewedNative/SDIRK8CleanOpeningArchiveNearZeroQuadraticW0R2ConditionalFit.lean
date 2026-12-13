module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareActualRestore
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearSlots
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0SampleRead
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Consume the exact outside-scale fit if supplied, and close
only the original W=0 residual r2. No closed integer check.
Only a mapped constant unit is cancelled, never time. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open ArchiveQ0.ExteriorPencil.ConstantColumns (normalized_map)
open VerticalHistorical (i38JetMk i38_jet_mk_eq_iff I38JetQuotient)

private theorem r2_peeled_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (g u v : R) :
    f (quadraticW0R12PeeledR2 g u v)=quadraticW0R12PeeledR2 (f g) (f u) (f v) := by
  have d (i j k : Fin 4) :
      f (Segre.det (normalized g u v i) (normalized g u v j) (normalized g u v k))=
        Segre.det (normalized (f g) (f u) (f v) i) (normalized (f g) (f u) (f v) j)
          (normalized (f g) (f u) (f v) k) := by
    rw [quadratic_det_map,normalized_map,normalized_map,normalized_map]
  simp only [quadraticW0R12PeeledR2,rearGuard,map_mul,map_sub,map_pow,map_ofNat,map_one,d]

theorem actual_quadratic_W0_r2_fit_of_linear {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (fit : QuadraticW0R2LinearFit quadraticW0R2BareCheckedTape) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb 2
    (X:K[X])^33∣quadraticNormalizedResidual X u v 2-X^3*q := by
  let m:=i38JetMk K 31
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u : K[X]:=C (1+a)
  let v : K[X]:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb 2
  let f:=m.comp (C:K→+*K[X])
  let d:=m (C (quadraticW0Den:K))
  have hd : (quadraticW0Den:K)≠0 := Nat.cast_ne_zero.mpr (by simp [quadraticW0Den])
  have hu : IsUnit (8*(quadraticW0Den:K)^14) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
  have hs : IsUnit (8*d^14) := by
    simpa only [f,d,RingHom.comp_apply,map_mul,map_pow,map_ofNat] using hu.map f
  have hS : ((quadraticW0R2OuterScale:ℤ):I38JetQuotient K 31)=m (C (quadraticW0R2OuterScale:K)) := by
    rw [Int.cast_natCast]
    exact (map_natCast f quadraticW0R2OuterScale).symm
  have hrestore : t^3*quadraticTapeRead t z quadraticW0R2BareCheckedTape=
      (8*d^14)*quadraticW0R12PeeledR2 t (m u) (m v) :=
    actual_quadratic_W0_r2_bare_restore a b ha hb
  have hfit : t^3*quadraticTapeRead t z quadraticW0R2BareCheckedTape=(8*d^14)*(t^2*m q) := by
    rw [quadratic_w0_r2_linear_tape_read t z quadraticW0R2BareCheckedTape fit,hS]
    exact quadratic_w0_r2_scaled_target_read m a b ha hb
  have eq := hs.mul_left_cancel (hrestore.symm.trans hfit)
  have h32 : (X:K[X])^32∣quadraticW0R12PeeledR2 X u v-X^2*q := by
    apply (i38_jet_mk_eq_iff (n:=31) _ _).mp
    change m (quadraticW0R12PeeledR2 X u v)=m (X^2*q)
    rw [r2_peeled_map,map_mul,map_pow]
    exact eq
  change (X:K[X])^33∣quadraticNormalizedResidual X u v 2-X^3*q
  have hpow : (X:K[X])^33=X*X^32 := pow_succ' (X:K[X]) 32
  have hq : (X:K[X])^3*q=X*(X^2*q) := by
    have ht : (X:K[X])^3=X*X^2 := pow_succ' (X:K[X]) 2
    rw [ht,mul_assoc]
  rw [hpow,quadratic_w0_r12_r2_peel,hq,←mul_sub]
  exact mul_dvd_mul_left (X:K[X]) h32

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
