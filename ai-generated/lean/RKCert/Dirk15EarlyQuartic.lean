module
public import RKCert.RadauGridLift
public import RKCert.Dirk15SignatureAlgebra
import RKCert.ReviewedNative.PhysicalEndpointMomentPorts
@[expose] public section
namespace RKCert.Paired.EarlyFifteen
open Polynomial RKCert.Endpoint RKCert.Paired.Signature
open RKCert.FixedPolynomial.Radau77569

private noncomputable def ratioExpr : MvPolynomial (Option (Fin 2)) ℤ :=
  15 * (MvPolynomial.X (some 1))^2 - 24 * MvPolynomial.X (some 1) * MvPolynomial.X (some 0)
  + 10 * (MvPolynomial.X (some 0))^2

private theorem ratioExpr_eval {R:Type*} [CommRing R] (a:Option (Fin 2)→R) :
    ratioExpr.eval₂ (Int.castRingHom R) a=15*(a (some 1))^2-24*a (some 1)*a (some 0)+10*(a (some 0))^2:=by
  change MvPolynomial.eval₂Hom (Int.castRingHom R) a ratioExpr=_
  simp [ratioExpr]

set_option maxRecDepth 10000 in
private theorem mod_ratio (i j:Fin 7) :
    15*(scaledRoot j.succ)^2-24*scaledRoot j.succ*scaledRoot i.succ+10*(scaledRoot i.succ)^2≠0:=by
  fin_cases i <;> fin_cases j <;> decide

variable {K:Type*} [Field K] [CharZero K]

/-- The exceptional quadratic from the degree-four 3+2 primitive gate
cannot occur at two nonzero clocks on the fixed order-15 forward grid.
Only integral fixed numerical roots, not tableau coefficients, specialize. -/
theorem fixed_ratio_ne {u v:K} (un:u≠0) (vn:v≠0)
    (ur:(radauLeft7:K[X]).eval u=0) (vr:(radauLeft7:K[X]).eval v=0) :
    15*v^2-24*v*u+10*u^2≠0:=by
  intro eq
  let a:Fin 2→K:=![u,v]
  obtain ⟨L⟩:=exists_grid_lift a (by intro i;fin_cases i <;> exact Or.inr (by first | exact ur | exact vr))
  have eqin:ratioExpr.eval₂ (Int.castRingHom K) (scaledInput a)=0:=by
    rw [ratioExpr_eval]
    change 15*(((-51480:ℤ):K)*v)^2-24*(((-51480:ℤ):K)*v)*(((-51480:ℤ):K)*u)
      +10*(((-51480:ℤ):K)*u)^2=0
    linear_combination (((-51480:ℤ):K)^2)*eq
  have z:=L.specialization.preserves ratioExpr eqin
  rw [ratioExpr_eval,L.decoded 0,L.decoded 1] at z
  obtain ⟨i,ei⟩:=Fin.eq_succ_of_ne_zero (L.nonorigin 0 un)
  obtain ⟨j,ej⟩:=Fin.eq_succ_of_ne_zero (L.nonorigin 1 vn)
  rw [ei,ej] at z
  have hz:L.specialization.embed (15*(scaledRoot j.succ)^2-24*scaledRoot j.succ*scaledRoot i.succ+
      10*(scaledRoot i.succ)^2)=0:=by simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat] using z
  exact mod_ratio i j (L.specialization.embed.injective (by rwa [map_zero]))

private theorem paid_affine (P:K[X]) (u v:K) (k:ℕ) :
    paidMoment ((X-C u)*P) v k=paidMoment P v (k+1)-u*paidMoment P v k:=by
  unfold paidMoment
  have h:X^k*((X-C u)*P)=X^(k+1)*P-u • (X^k*P):=by
    rw [pow_succ,smul_eq_C_mul];ring
  change (formalPrimitiveLinear _).eval v=_
  rw [h,map_sub,map_smul,smul_eq_C_mul,eval_sub,eval_mul,eval_C]
  rfl

set_option maxHeartbeats 1000000 in
/-- Degree-four 3+2 moment detection at two nonzero distinct fixed-grid
clocks. Over a general characteristic-zero field, the finite ratio
certificate is essential; we do not use a sign argument over that field. -/
theorem quartic_three_two_impossible (P:K[X]) (pn:P≠0) (dp:P.natDegree≤4)
    {u v:K} (un:u≠0) (vn:v≠0) (vu:v≠u)
    (ur:(radauLeft7:K[X]).eval u=0) (vr:(radauLeft7:K[X]).eval v=0)
    (f₁:paidMoment P u 1=0) (f₂:paidMoment P u 2=0) (f₃:paidMoment P u 3=0)
    (g₁:paidMoment ((X-C u)*P) v 1=0)
    (g₂:paidMoment ((X-C u)*P) v 2=0):False:=by
  classical
  let e := toFn 5 P
  have rep : ofFn 5 e=P := ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)
  have rows (x : K) (k : ℕ) : paidMoment P x k=moment e x k := by
    simpa only [paidMoment,rep] using RKCert.EndpointPhysical.formalPrimitive_moment e x k
  have first (k : Fin 3) : paidMoment P u (k.val+1)=0 := by
    fin_cases k
    · exact f₁
    · exact f₂
    · exact f₃
  have paid : RKCert.EndpointPhysical.tests e u v 3 := by
    refine ⟨fun k => (rows u _).symm.trans (first k), ?_, ?_⟩
    · simpa only [paid_affine,rows] using g₁
    · simpa only [paid_affine,rows] using g₂
  rcases quartic_three_two _ (v/u) (div_ne_zero vn un)
      (fun h => vu ((div_eq_one_iff_eq un).mp h))
      (RKCert.EndpointPhysical.normalize un paid) with z | q
  · apply pn
    rw [←rep,(RKCert.EndpointPhysical.rescale_eq_zero_iff e un).mp z,map_zero]
  · apply fixed_ratio_ne un vn ur vr
    have uv : u*(v/u)=v := by rw [mul_comm,div_mul_cancel₀ _ un]
    rw [←uv]
    linear_combination u^2*q
end RKCert.Paired.EarlyFifteen
