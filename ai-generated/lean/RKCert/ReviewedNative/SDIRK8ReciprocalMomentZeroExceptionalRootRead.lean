module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroScalarJet
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroPoly
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentJetCongruence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two exceptional quadratics are simple factors not only in the
residue field. Reducing the actual Segre polynomial modulo (x) pays
their principal divisibility, so Newton correction is legitimate
without a discrete valuation or a Henselian hypothesis. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial PrincipalPower ZeroGuards

variable {R : Type*} [CommRing R]

theorem zero_exception_constant_ne [Nontrivial R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem zero_A_factor_guards [IsDomain R] (w : R) (hp : (1031:R)=0)
    (root : 3*(w*(w+1))+1=0) :
    3*(2*w+1)≠0 ∧ 5*(w*(w+1))+1≠0 ∧ genericG (w*(w+1))≠0 := by
  refine ⟨?_,?_,?_⟩
  · intro gone
    have e : 3*(2*w+1)^2+1=0:=by linear_combination 4*root
    have z : 3*(2*w+1)^2=0:=by rw [pow_two,←mul_assoc,gone,zero_mul]
    rw [z,zero_add] at e
    exact one_ne_zero e
  · intro gone
    have e : 3*(5*(w*(w+1))+1)= -2:=by linear_combination 5*root
    rw [gone,mul_zero] at e
    exact neg_ne_zero.mpr (residue_two_ne hp) e.symm
  · intro gone
    exact generic_simple_ne _ hp gone (by simp [simpleGuard,root])

theorem zero_B_factor_guards [IsDomain R] (w : R) (hp : (1031:R)=0)
    (root : 5*(w*(w+1))+1=0) :
    5*(2*w+1)≠0 ∧ 3*(w*(w+1))+1≠0 ∧ genericG (w*(w+1))≠0 := by
  refine ⟨?_,?_,?_⟩
  · intro gone
    have e : 5*(2*w+1)^2=1:=by linear_combination 4*root
    rw [pow_two,←mul_assoc,gone,zero_mul] at e
    exact zero_ne_one e
  · intro gone
    have e : 5*(3*(w*(w+1))+1)=2:=by linear_combination 3*root
    rw [gone,mul_zero] at e
    exact residue_two_ne hp e.symm
  · intro gone
    exact generic_simple_ne _ hp gone (by simp [simpleGuard,root])

noncomputable def zeroQuadratic (n : R) : R[X] := C n*(X*(X+1))+1
noncomputable def zeroGPolynomial (R : Type*) [CommRing R] : R[X] := genericG (X*(X+1))
noncomputable def zeroFactors (R : Type*) [CommRing R] : R[X] :=
  zeroQuadratic 3*zeroQuadratic 5*zeroGPolynomial R

theorem zero_quadratic_eval (n w : R) : (zeroQuadratic n).eval w=n*(w*(w+1))+1 := by
  simp [zeroQuadratic]

theorem zero_quadratic_derivative (n w : R) :
    (zeroQuadratic n).derivative.eval w=n*(2*w+1) := by
  simp [zeroQuadratic,derivative_mul]
  ring

theorem zero_g_eval (w : R) : (zeroGPolynomial R).eval w=genericG (w*(w+1)) := by
  simp [zeroGPolynomial,genericG]

theorem zero_factors_eval (w : R) :
    (zeroFactors R).eval w=(3*(w*(w+1))+1)*(5*(w*(w+1))+1)*genericG (w*(w+1)) := by
  simp only [zeroFactors,eval_mul,zero_quadratic_eval,zero_g_eval]

theorem zero_A_derivative (w : R) (root : 3*(w*(w+1))+1=0) :
    (zeroFactors R).derivative.eval w=
      3*(2*w+1)*(5*(w*(w+1))+1)*genericG (w*(w+1)) := by
  simp only [zeroFactors,derivative_mul,eval_add,eval_mul,zero_quadratic_eval,zero_quadratic_derivative,zero_g_eval,root]
  ring

theorem zero_B_derivative (w : R) (root : 5*(w*(w+1))+1=0) :
    (zeroFactors R).derivative.eval w=
      (3*(w*(w+1))+1)*(5*(2*w+1))*genericG (w*(w+1)) := by
  simp only [zeroFactors,derivative_mul,eval_add,eval_mul,zero_quadratic_eval,zero_quadratic_derivative,zero_g_eval,root]
  ring

variable {S : Type*} [CommRing S]

theorem zero_reduced_scaled (f : R→+*S) (x a b ct cq j : R)
    (hx : f x=0) (ht : 2*f ct=1) (hq : f cq=1) :
    C ((2:S)^6)*(zeroPoly x a b ct cq j).map f=
      C ((10752:S)^6*(f a)^3*995742720000)*zeroFactors S := by
  simpa only [map_mul,map_pow,map_ofNat,zeroFactors,zeroQuadratic,zeroGPolynomial,mul_assoc]
    using zeroPoly_reduced f x a b ct cq j hx ht hq

theorem zero_A_poly_derivative_ne [IsDomain S] (f : R→+*S) (x a b ct cq j : R)
    (hx : f x=0) (ht : 2*f ct=1) (hq : f cq=1) (na : f a≠0) (hp : (1031:S)=0)
    (w : S) (root : 3*(w*(w+1))+1=0) :
    ((zeroPoly x a b ct cq j).map f).derivative.eval w≠0 := by
  have sc:=residue_zero_scale_ne hp
  have nd : (10752:S)^6*(f a)^3*995742720000≠0:=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ sc.1) (pow_ne_zero _ na)) sc.2
  obtain ⟨u,v,g⟩:=zero_A_factor_guards w hp root
  have live : (zeroFactors S).derivative.eval w≠0:=by
    rw [zero_A_derivative w root]
    exact mul_ne_zero (mul_ne_zero u v) g
  exact derivative_ne_of_scaled_factor _ _ _ _ w (zero_reduced_scaled f x a b ct cq j hx ht hq) nd live

theorem zero_B_poly_derivative_ne [IsDomain S] (f : R→+*S) (x a b ct cq j : R)
    (hx : f x=0) (ht : 2*f ct=1) (hq : f cq=1) (na : f a≠0) (hp : (1031:S)=0)
    (w : S) (root : 5*(w*(w+1))+1=0) :
    ((zeroPoly x a b ct cq j).map f).derivative.eval w≠0 := by
  have sc:=residue_zero_scale_ne hp
  have nd : (10752:S)^6*(f a)^3*995742720000≠0:=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ sc.1) (pow_ne_zero _ na)) sc.2
  obtain ⟨u,v,g⟩:=zero_B_factor_guards w hp root
  have live : (zeroFactors S).derivative.eval w≠0:=by
    rw [zero_B_derivative w root]
    exact mul_ne_zero (mul_ne_zero v u) g
  exact derivative_ne_of_scaled_factor _ _ _ _ w (zero_reduced_scaled f x a b ct cq j hx ht hq) nd live

variable {K : Type*} [Field K]

theorem zero_factor_principal_product (T : ValuationSubring K) (x a b V W ct cq j : T)
    (F : ZeroScalarFits V ct cq j) (vfit : V=x*W)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (root : (zeroPoly x a b ct cq j).eval W=0) :
    jetMap x 1 ((3*(W*(W+1))+1)*(5*(W*(W+1))+1)*genericG (W*(W+1)))=0 := by
  let ρ:=IsLocalRing.residue T
  let f:=jetMap x 1
  have fx : f x=0:=by simpa only [pow_one] using jet_power_zero x 1
  have fv : f V=0:=by rw [vfit,map_mul,fx,zero_mul]
  obtain ⟨ht,hq⟩:=zero_scalar_at_zero (f V) (f ct) (f cq) (f j) (F.map f) fv
  have e:=congrArg (fun p : (JetRing x 1)[X]=>p.eval (f W))
    (zero_reduced_scaled f x a b ct cq j fx ht hq)
  have z : (10752:JetRing x 1)^6*(f a)^3*995742720000*(zeroFactors (JetRing x 1)).eval (f W)=0:=by
    simpa only [eval_mul,eval_C,eval_map_apply,root,map_zero,mul_zero] using e.symm
  have sc:=residue_zero_scale_ne hp
  have u1 : IsUnit (10752:T):=residue_ne_isUnit T _ (by simpa only [map_ofNat] using sc.1)
  have u2 : IsUnit (995742720000:T):=residue_ne_isUnit T _ (by simpa only [map_ofNat] using sc.2)
  have uk : IsUnit ((10752:JetRing x 1)^6*(f a)^3*995742720000):=by
    simpa only [map_mul,map_pow,map_ofNat] using (((u1.pow 6).mul ((residue_ne_isUnit T a na).pow 3)).mul u2).map f
  have p : (zeroFactors (JetRing x 1)).eval (f W)=0:=
    uk.mul_right_inj.mp (by simpa only [mul_zero] using z)
  rw [zero_factors_eval] at p
  change f _=0
  simpa [genericG,map_ofNat] using p

theorem zero_A_principal_root (T : ValuationSubring K) (x a b V W ct cq j : T)
    (F : ZeroScalarFits V ct cq j) (vfit : V=x*W)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (root : (zeroPoly x a b ct cq j).eval W=0)
    (A : 3*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0) :
    x∣3*(W*(W+1))+1 := by
  let ρ:=IsLocalRing.residue T
  let f:=jetMap x 1
  obtain ⟨_,hB,hG⟩:=zero_A_factor_guards (ρ W) hp A
  have uB : IsUnit (f (5*(W*(W+1))+1)):=
    (residue_ne_isUnit T _ (by simpa [map_ofNat] using hB)).map f
  have uG : IsUnit (f (genericG (W*(W+1)))):=
    (residue_ne_isUnit T _ (by simpa [genericG,map_ofNat] using hG)).map f
  have e:=zero_factor_principal_product T x a b V W ct cq j F vfit na hp root
  change f _=0 at e
  simp only [map_mul] at e
  have z : f (3*(W*(W+1))+1)=0:=by
    apply uB.mul_left_inj.mp
    apply uG.mul_left_inj.mp
    simpa only [zero_mul] using e
  have n : Near x 1 (3*(W*(W+1))+1) 0:=(near_iff_jet x 1 _ _).2 (by simpa only [map_zero] using z)
  simpa only [Near,pow_one,sub_zero] using n

theorem zero_B_principal_root (T : ValuationSubring K) (x a b V W ct cq j : T)
    (F : ZeroScalarFits V ct cq j) (vfit : V=x*W)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (root : (zeroPoly x a b ct cq j).eval W=0)
    (B : 5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0) :
    x∣5*(W*(W+1))+1 := by
  let ρ:=IsLocalRing.residue T
  let f:=jetMap x 1
  obtain ⟨_,hA,hG⟩:=zero_B_factor_guards (ρ W) hp B
  have uA : IsUnit (f (3*(W*(W+1))+1)):=
    (residue_ne_isUnit T _ (by simpa [map_ofNat] using hA)).map f
  have uG : IsUnit (f (genericG (W*(W+1)))):=
    (residue_ne_isUnit T _ (by simpa [genericG,map_ofNat] using hG)).map f
  have e:=zero_factor_principal_product T x a b V W ct cq j F vfit na hp root
  change f _=0 at e
  simp only [map_mul] at e
  have z : f (5*(W*(W+1))+1)=0:=by
    apply uA.mul_right_inj.mp
    apply uG.mul_left_inj.mp
    simpa only [zero_mul,mul_zero] using e
  have n : Near x 1 (5*(W*(W+1))+1) 0:=(near_iff_jet x 1 _ _).2 (by simpa only [map_zero] using z)
  simpa only [Near,pow_one,sub_zero] using n

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
