module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOnePoly
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneLinearJet
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneLift
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentJetCongruence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Exact first-order lift of the already existing linear one-center
root, using the simple reduced cubic and the tiny nilpotent kernel.
No Hensel existence or discrete value group is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial PrincipalPower

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def oneCubic (R : Type*) [CommRing R] : R[X] :=
  (2*X+1)*((8*X+4)^2-5)

theorem oneCubic_derivative_at_linear (w : R) (linear : 2*w+1=0) :
    (oneCubic R).derivative.eval w= -10 := by
  have z : 8*w+4=0:=by linear_combination 4*linear
  norm_num [oneCubic,derivative_mul,derivative_add,derivative_sub,derivative_sq,linear,z]

theorem one_poly_derivative_live [IsDomain S] (f : R→+*S) (x a b t : R)
    (hx : f x=0) (ht : f t=0) (na : f a≠0) (hp : (1031:S)=0)
    (w : S) (linear : 2*w+1=0) :
    ((onePoly x a b t).map f).derivative.eval w≠0 := by
  have fac : C ((2880:S)^6)*(onePoly x a b t).map f=
      C ((16:S)^2*120*(40320:S)^12*(f a)^3)*oneCubic S:=by
    simpa only [map_ofNat,map_mul,map_pow,oneCubic,mul_assoc] using
      onePoly_reduced f x a b t hx ht
  have nd : (16:S)^2*120*(40320:S)^12*(f a)^3≠0:=
    mul_ne_zero (mul_ne_zero (residue_one_scale_ne hp) (pow_ne_zero _ (residue_mass_ne hp))) (pow_ne_zero _ na)
  have live : (oneCubic S).derivative.eval w≠0:=by
    rw [oneCubic_derivative_at_linear w linear]
    have e : (10:S)*928=1+1031*9:=by norm_num
    apply neg_ne_zero.mpr
    intro z
    rw [z,zero_mul,hp,zero_mul,add_zero] at e
    exact zero_ne_one e
  exact derivative_ne_of_scaled_factor _ _ _ _ w fac nd live

theorem one_candidate_cofs_map (f : R→+*S) (x a b t w : R) (zero : f t=0) :
    (cofactors (chartCols x a b (oneHead w (w^2*t)) (oneRhat (w^2*t))
      (oneRz w (w^2*t) t))).map f=
      cofactors (oneLinearCols (f x) (f a) (f b) (f w)) := by
  have q0 : f (w^2*t)=0:=by rw [map_mul,map_pow,zero,mul_zero]
  have h : (oneHead w (w^2*t)).map f=oneHead (f w) 0:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneHead,q0]
  have r : (oneRhat (w^2*t)).map f=oneRhat 0:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneRhat,q0]
  have z : (oneRz w (w^2*t) t).map f=oneRz (f w) 0 0:=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,oneRz,zero,q0]
  unfold oneLinearCols
  rw [map_cofactors,map_chartCols,h,r,z]

end Ring

variable {K : Type*} [Field K]

theorem one_linear_root_and_cofactor_jets (T : ValuationSubring K)
    (x a b W Q t Cc : T) (alpha : K) (D : LiftedChart T x a b (1-alpha))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (linear : 2*IsLocalRing.residue T W+1=0)
    (relation : Q=W^2*t) (tp : t=x^3*Cc)
    (h : D.h=oneHead W Q) (rh : D.rh=oneRhat Q) (rz : D.rz=oneRz W Q t) :
    ∃ H J : T, 2*H=1 ∧ 6*J=1 ∧ Near x 2 W (-H-J*x) ∧
      Near x 2 (a*D.cofs.k0) (x*(1-a)*D.cofs.k1) ∧
      Near x 2 (24*D.cofs.k3) ((4+x)*D.cofs.k1) := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  have n2 : ρ (2:T)≠0:=by simpa only [map_ofNat] using residue_two_ne hp
  have n6 : ρ (6:T)≠0:=by
    rw [map_ofNat]
    have e : (6:IsLocalRing.ResidueField T)*172=1+1031:=by norm_num
    intro z
    rw [z,zero_mul,hp,add_zero] at e
    exact zero_ne_one e
  have n24 : ρ (24:T)≠0:=by
    rw [map_ofNat]
    have e : (24:IsLocalRing.ResidueField T)*43=1+1031:=by norm_num
    intro z
    rw [z,zero_mul,hp,add_zero] at e
    exact zero_ne_one e
  let H:=unitReciprocal T (2:T) n2
  let J:=unitReciprocal T (6:T) n6
  have hH : 2*H=1:=by
    apply Subtype.ext
    exact mul_inv_cancel₀ (coe_ne_zero_of_residue_ne T (2:T) n2)
  have hJ : 6*J=1:=by
    apply Subtype.ext
    exact mul_inv_cancel₀ (coe_ne_zero_of_residue_ne T (6:T) n6)
  let star:=-H-J*x
  have sfit : 6*star= -3-x:=by
    unfold star
    linear_combination -3*hH-x*hJ
  have Hρ : 2*ρ H=1:=by simpa only [map_mul,map_ofNat,map_one] using congrArg ρ hH
  have wH : ρ W= -(ρ H):=by
    apply mul_left_cancel₀ (residue_two_ne hp)
    linear_combination linear+Hρ
  have starρ : ρ star= -(ρ H):=by simp [star,sx]
  have same : ρ W=ρ star:=wH.trans starρ.symm
  have slin : 2*ρ star+1=0:=by rw [←same];exact linear
  have t0 : ρ t=0:=by simp [tp,sx]
  let P:=onePoly x a b t
  have root : P.eval W=0:=by
    unfold P
    rw [onePoly_eval,←relation,←h,←rh,←rz]
    exact D.segre_zero nx
  have deriv := one_poly_derivative_live ρ x a b t small t0 na hp (ρ star) slin
  let f:=jetMap x 2
  have nil : (f x)^2=0:=jet_power_zero x 2
  have f3 : (f x)^3=0:=by
    calc
      (f x)^3=(f x)^2*f x:=pow_succ (f x) 2
      _=0:=by rw [nil,zero_mul]
  have ft : f t=0:=by
    calc
      f t=f (x^3*Cc):=congrArg f tp
      _=(f x)^3*f Cc:=by simp only [map_mul,map_pow]
      _=0:=by rw [f3,zero_mul]
  have wfit : 6*f star= -3-f x:=by
    simpa only [map_mul,map_ofNat,map_sub,map_neg] using congrArg f sfit
  have u6 : IsUnit (6:JetRing x 2):=by simpa only [map_ofNat] using (residue_ne_isUnit T (6:T) n6).map f
  have u24 : IsUnit (24:JetRing x 2):=by simpa only [map_ofNat] using (residue_ne_isUnit T (24:T) n24).map f
  have ua : IsUnit (f a):=(residue_ne_isUnit T a na).map f
  have ca:=one_linear_candidate_cofactors (f x) (f a) (f b) (f star) nil wfit u6 u24 ua
  have van : f (P.eval star)=0:=by
    unfold P
    rw [onePoly_eval,map_segre,one_candidate_cofs_map f x a b t star ft]
    exact ca.2.2
  have nearP : Near x 2 (P.eval star) 0:=by
    apply (near_iff_jet x 2 _ _).2
    change f (P.eval star)=f 0
    rw [map_zero]
    exact van
  have approx : x^2∣P.eval star:=by simpa only [Near,sub_zero] using nearP
  have near:=polynomial_near_of_simple_residue_root T P W star x 2 same deriv root approx
  have read : f W=f star:=(near_iff_jet x 2 _ _).1 near
  have qm : D.cofs.map f=cofactors (oneLinearCols (f x) (f a) (f b) (f star)):=by
    unfold LiftedChart.cofs LiftedChart.cols
    rw [h,rh,rz,relation,one_candidate_cofs_map f x a b t W ft,read]
  dsimp only at ca
  rw [←qm] at ca
  refine ⟨H,J,hH,hJ,near,?_,?_⟩
  · apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_mul,map_sub,map_one] using ca.1
  · apply (near_iff_jet x 2 _ _).2
    simpa only [FourScalars.map,map_mul,map_add,map_ofNat] using ca.2.1

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
