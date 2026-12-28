module

public import RKCert.ReviewedNative.Chronological.SquareCircuitDifferential
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The spectral annihilator can be proved without trigonometry.
The trace of the first-kind Chebyshev polynomials at the roots of T_d
is obtained by interpolation and the backward second-kind recurrence. -/
namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial Polynomial.Chebyshev
open scoped BigOperators Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def sitePolynomial (S : Finset K) : K[X] := ∏ x ∈ S, (X-C x)

def eraseSite (S : Finset K) (x : K) : K[X] := sitePolynomial (S.erase x)

omit [CharZero K] in
theorem sitePolynomial_monic (S : Finset K) : (sitePolynomial S).Monic :=
  monic_prod_X_sub_C id S

omit [CharZero K] in
@[simp] theorem sitePolynomial_degree (S : Finset K) : (sitePolynomial S).natDegree=S.card := by
  unfold sitePolynomial
  rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]
  simp

omit [CharZero K] in
theorem sitePolynomial_factor (S : Finset K) {x : K} (hx : x∈S) :
    sitePolynomial S = (X-C x)*eraseSite S x := by
  exact (Finset.mul_prod_erase S (fun y => X-C y) hx).symm

theorem sitePolynomial_eval (S : Finset K) {x : K} (hx : x∈S) :
    (sitePolynomial S).eval x=0 := by
  rw [sitePolynomial_factor S hx, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

theorem sitePolynomial_derivative (S : Finset K) {x : K} (hx : x∈S) :
    (derivative (sitePolynomial S)).eval x=(eraseSite S x).eval x := by
  rw [sitePolynomial_factor S hx, derivative_mul]
  simp

theorem eraseSite_eval_other (S : Finset K) {x y : K} (hy : y∈S) (hne : y≠x) :
    (eraseSite S x).eval y=0 :=
  sitePolynomial_eval _ (Finset.mem_erase.mpr ⟨hne,hy⟩)

theorem eraseSite_degree (S : Finset K) {x : K} (hx : x∈S) :
    (eraseSite S x).natDegree=S.card-1 := by
  simp [eraseSite, Finset.card_erase_of_mem hx]

theorem eraseSite_coeff (S : Finset K) {x : K} (hx : x∈S) :
    (eraseSite S x).coeff (S.card-1)=1 := by
  rw [← eraseSite_degree S hx]
  exact (sitePolynomial_monic (S.erase x)).coeff_natDegree

/-- The monic product of the d distinct roots is the first-kind
Chebyshev polynomial divided by its leading coefficient. -/
theorem cheb_factor (S : Finset K) {d : ℕ} (card : S.card=d)
    (roots : ∀ x∈S, (T K d).eval x=0) :
    T K d = C ((T K d).leadingCoeff) * sitePolynomial S := by
  have hD : sitePolynomial S ∣ T K d := by
    unfold sitePolynomial
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact pairwise_coprime_X_sub_C (s:=id) Function.injective_id hxy
    · intro x hx
      exact dvd_iff_isRoot.mpr (roots x hx)
  have hC : (C ((T K d).leadingCoeff) : K[X]) ∣ (1:K[X]) := by
    apply (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (T_ne_zero K d)))).dvd
  have hdvd : C ((T K d).leadingCoeff) * sitePolynomial S ∣ T K d := by
    obtain ⟨q,hq⟩:=hD
    obtain ⟨r,hr⟩:=hC
    refine ⟨r*q,?_⟩
    calc
      T K d = sitePolynomial S*q := hq
      _ = (1:K[X])*sitePolynomial S*q := by simp
      _ = _ := by rw [hr]; ring
  apply (eq_of_dvd_of_natDegree_le_of_leadingCoeff hdvd _ _).symm
  · rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr (T_ne_zero K d)),sitePolynomial_degree,
      card,natDegree_T,Int.natAbs_natCast]
  · rw [leadingCoeff_mul,leadingCoeff_C,(sitePolynomial_monic S).leadingCoeff,mul_one]

omit [CharZero K] in
/-- At a root of T_d, the product U_{d-1} T_m is the backward
second-kind polynomial U_{d-1-m}. -/
theorem cheb_backward (d m : ℕ) (x : K) (root : (T K d).eval x=0) :
    (U K ((d:ℤ)-1)).eval x * (T K m).eval x =
      (U K ((d:ℤ)-1-m)).eval x := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := congrArg (eval x) (T_eq_X_mul_U_sub_U K ((d:ℤ)-2))
    simp only [show (d:ℤ)-2+2=d by omega, show (d:ℤ)-2+1=d-1 by omega,
      eval_sub,eval_mul,eval_X,root] at h
    change (U K ((d:ℤ)-1)).eval x * (T K 1).eval x = (U K ((d:ℤ)-1-1)).eval x
    rw [T_one,eval_X]
    have he : (d:ℤ)-1-1=d-2 := by ring
    rw [he]
    linear_combination -h
  | more m ih0 ih1 =>
    have hT := congrArg (eval x) (T_add_two K (m:ℤ))
    simp only [eval_sub,eval_mul,eval_X,eval_ofNat] at hT
    have hU := congrArg (eval x) (U_sub_two K ((d:ℤ)-1-m))
    simp only [eval_sub,eval_mul,eval_X,eval_ofNat] at hU
    push_cast
    have h0 : (d:ℤ)-1-(m+2)=((d:ℤ)-1-m)-2 := by ring
    have h1 : (d:ℤ)-1-(m+1)=((d:ℤ)-1-m)-1 := by ring
    rw [h0,hU,hT]
    push_cast at ih1
    rw [← h1, ← ih1, ← ih0]
    ring

/-- The polynomial interpolating T_m(x) times the derivative of the
monic site polynomial. Its leading coefficient is the desired trace. -/
def traceInterpolant (S : Finset K) (m : ℕ) : K[X] :=
  ∑ x ∈ S, C ((T K m).eval x) * eraseSite S x

theorem traceInterpolant_degree (S : Finset K) (m : ℕ) :
    (traceInterpolant S m).natDegree≤S.card-1 := by
  apply natDegree_sum_le_of_forall_le
  intro x hx
  exact (natDegree_C_mul_le _ _).trans (eraseSite_degree S hx).le

theorem traceInterpolant_coeff (S : Finset K) (m : ℕ) :
    (traceInterpolant S m).coeff (S.card-1) = ∑ x ∈ S, (T K m).eval x := by
  unfold traceInterpolant
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro x hx
  rw [coeff_C_mul,eraseSite_coeff S hx,mul_one]

theorem traceInterpolant_eval (S : Finset K) (m : ℕ) {x : K} (hx : x∈S) :
    (traceInterpolant S m).eval x=(T K m).eval x*(eraseSite S x).eval x := by
  unfold traceInterpolant
  rw [eval_finsetSum,Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    rw [eval_mul,eraseSite_eval_other S hx hne.symm,mul_zero]
  · exact fun h => (h hx).elim

theorem trace_cheb_low (S : Finset K) {d m : ℕ} (card : S.card=d)
    (roots : ∀ x∈S, (T K d).eval x=0) (hm0 : 0<m) (hm : m<d) :
    (∑ x ∈ S, (T K m).eval x)=0 := by
  let c := (T K d).leadingCoeff
  have hc : c≠0 := leadingCoeff_ne_zero.mpr (T_ne_zero K d)
  have hfactor := cheb_factor S card roots
  have hD : derivative (T K d)=C c * derivative (sitePolynomial S) := by
    change derivative (T K d)=C ((T K d).leadingCoeff) * _
    conv_lhs => rw [hfactor,derivative_C_mul]
  have hD' : C (d:K)*U K ((d:ℤ)-1)=C c * derivative (sitePolynomial S) := by
    simpa only [T_derivative_eq_U,Int.cast_natCast,C_eq_natCast] using hD
  have hnd : (U K ((d:ℤ)-1-m)).natDegree=d-1-m := by
    rw [natDegree_U]
    have hi : (d:ℤ)-1-m+1=(d:ℤ)-m := by ring
    rw [hi]
    omega
  have hpoly : C c * traceInterpolant S m = C (d:K)*U K ((d:ℤ)-1-m) := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
    · intro x hx
      have hdx := congrArg (eval x) hD'
      simp only [eval_mul,eval_C,sitePolynomial_derivative S hx] at hdx
      rw [eval_mul,eval_C,traceInterpolant_eval S m hx,eval_mul,eval_C,
        ← cheb_backward d m x (roots x hx)]
      linear_combination (T K m).eval x * (-hdx)
    · have h1 := (natDegree_C_mul_le c (traceInterpolant S m)).trans (traceInterpolant_degree S m)
      have h2 := natDegree_C_mul_le (d:K) (U K ((d:ℤ)-1-m))
      rw [hnd] at h2
      rw [card] at h1 ⊢
      exact max_lt (by omega) (by omega)
  have hcoeff := congrArg (fun P : K[X] => P.coeff (d-1)) hpoly
  have hz : (U K ((d:ℤ)-1-m)).coeff (d-1)=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_C_mul, ← card, traceInterpolant_coeff, card, coeff_C_mul, hz, mul_zero] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_left hc

omit [CharZero K] in
theorem cheb_root_shift (d m : ℕ) (x : K) (root : (T K d).eval x=0) :
    (T K (m+2*d:ℕ)).eval x=-(T K m).eval x := by
  have h := congrArg (eval x) (T_mul_T K ((m:ℤ)+d) d)
  simp only [eval_mul,eval_ofNat,eval_add,root,mul_zero,add_sub_cancel_right] at h
  have he : (m:ℤ)+d+d=(m+2*d:ℕ) := by push_cast; ring
  rw [he] at h
  linear_combination -h

omit [CharZero K] in
theorem cheb_root_reflect (d m : ℕ) (x : K) (root : (T K d).eval x=0)
    (_hm : d≤m) (hm' : m≤2*d) :
    (T K m).eval x=-(T K (2*d-m:ℕ)).eval x := by
  have h := congrArg (eval x) (T_mul_T K d ((m:ℤ)-d))
  simp only [eval_mul,eval_ofNat,eval_add,root,mul_zero,zero_mul] at h
  have h1 : (d:ℤ)+(m-d)=m := by omega
  have h2 : (d:ℤ)-(m-d)=(2*d-m:ℕ) := by omega
  rw [h1,h2] at h
  linear_combination -h

/-- At the roots of T_d, the trace of T_m vanishes except at
multiples of 2d. This is an algebraic statement over a field. -/
theorem trace_cheb (S : Finset K) {d : ℕ} (card : S.card=d)
    (roots : ∀ x∈S, (T K d).eval x=0) (hd : 0<d) (m : ℕ)
    (hnot : ¬2*d∣m) :
    (∑ x ∈ S, (T K m).eval x)=0 := by
  induction m using Nat.strong_induction_on
  rename_i m ih
  by_cases hm : m<d
  · have hp : 0<m := by
      by_contra hn
      have h0 : m=0 := by omega
      exact hnot (h0 ▸ dvd_zero _)
    exact trace_cheb_low S card roots hp hm
  by_cases he : m=d
  · subst m
    exact Finset.sum_eq_zero roots
  by_cases hb : m<2*d
  · have h : ∀ x∈S, (T K m).eval x=-(T K (2*d-m:ℕ)).eval x :=
      fun x hx => cheb_root_reflect d m x (roots x hx) (by omega) (by omega)
    rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib,
      trace_cheb_low S card roots (by omega) (by omega), neg_zero]
  have hdiv : ¬2*d∣m-2*d := by
    intro h
    apply hnot
    have hh := Nat.dvd_add h (dvd_refl (2*d))
    rwa [Nat.sub_add_cancel (by omega)] at hh
  have h : ∀ x∈S, (T K m).eval x=-(T K (m-2*d:ℕ)).eval x := by
    intro x hx
    have heq : m-2*d+2*d=m := Nat.sub_add_cancel (by omega)
    simpa only [heq] using cheb_root_shift d (m-2*d) x (roots x hx)
  rw [Finset.sum_congr rfl h,Finset.sum_neg_distrib,ih _ (by omega) hdiv,neg_zero]

omit [CharZero K] in
theorem factor_cheb_eigen (ell : K) (m : ℕ) :
    differentialFactor ell (T K m)=(ell-(m:K)^2) • T K m := by
  unfold differentialFactor principal
  rw [one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T]
  simp only [Int.cast_natCast,smul_eq_C_mul,map_sub,map_pow,C_eq_natCast]
  ring

def factorProductMap (ls : List K) : Module.End K K[X] :=
  match ls with
  | [] => LinearMap.id
  | ell::tail => (factorMap ell).comp (factorProductMap tail)

omit [CharZero K] in
@[simp] theorem factorProductMap_apply (ls : List K) (G : K[X]) :
    factorProductMap ls G=factorProduct ls G := by
  induction ls with
  | nil => rfl
  | cons ell ls ih =>
    simp only [factorProductMap,LinearMap.comp_apply,ih,factorMap_apply,factorProduct]

theorem factorProduct_cheb (ls : List K) (m : ℕ) :
    factorProduct ls (T K m)=(ls.map (fun ell=>ell-(m:K)^2)).prod • T K m := by
  induction ls with
  | nil => simp [factorProduct]
  | cons ell ls ih =>
    rw [factorProduct,ih,← factorMap_apply,map_smul,factorMap_apply,factor_cheb_eigen,smul_smul]
    simp [mul_comm]

def chebFactors (d : ℕ) : List K :=
  (List.range (d/2)).map (fun r => ((2*d*r:ℕ):K)^2)

omit [CharZero K] in
@[simp] theorem chebFactors_length (d : ℕ) : (chebFactors (K:=K) d).length=d/2 := by
  simp [chebFactors]

theorem chebFactors_kill_mode {d m : ℕ} (_hd : 0<d) (hm : m<d*d)
    (heven : 2 ∣ d) (hdiv : 2*d∣m) :
    factorProduct (chebFactors d) (T K m)=0 := by
  obtain ⟨r,hr⟩:=hdiv
  have hd' : d=2*(d/2) := by omega
  have hbound : r<d/2 := by
    by_contra h
    have hh : 2*d*(d/2) ≤ 2*d*r := Nat.mul_le_mul_left _ (by omega)
    have heq : 2*d*(d/2)=d*d := by
      calc
        _ = d*(2*(d/2)) := by ring
        _ = _ := by rw [← hd']
    omega
  rw [factorProduct_cheb]
  have hzero : (0:K) ∈ ((chebFactors (K:=K) d).map (fun ell=>ell-(m:K)^2)) := by
    simp only [chebFactors,List.map_map,List.mem_map,List.mem_range,Function.comp_apply]
    refine ⟨r,hbound,?_⟩
    rw [←hr,sub_self]
  rw [List.prod_eq_zero hzero,zero_smul]

def evalSum (S : Finset K) : K[X] →ₗ[K] K := ∑ x∈S, Polynomial.leval x

omit [CharZero K] in
@[simp] theorem evalSum_apply (S : Finset K) (G : K[X]) :
    evalSum S G=∑ x∈S, G.eval x := by simp [evalSum]

theorem cheb_factor_trace_zero (S : Finset K) {d : ℕ} (card : S.card=d)
    (roots : ∀ x∈S, (T K d).eval x=0) (hd : 0<d) (heven : 2∣d)
    {m : ℕ} (hm : m<d*d) :
    evalSum S (factorProduct (chebFactors d) (T K m))=0 := by
  by_cases hdiv : 2*d∣m
  · rw [chebFactors_kill_mode hd hm heven hdiv,map_zero]
  · rw [factorProduct_cheb,map_smul,evalSum_apply,trace_cheb S card roots hd m hdiv,smul_zero]

/-- The second spectral identity: the product of d/2 differential
factors annihilates the evaluation sum of every polynomial of degree
below d². No ordering or analytic functions occur in this proof. -/
theorem cheb_differential_annihilator (S : Finset K) {d : ℕ} (card : S.card=d)
    (roots : ∀ x∈S, (T K d).eval x=0) (hd : 0<d) (heven : 2∣d)
    (G : K[X]) (hg : G.natDegree<d*d) :
    (∑ x∈S, (differentialApply d (factorCoeffs (chebFactors d)) G).eval x)=0 := by
  have hd' : d=2*(chebFactors (K:=K) d).length := by rw [chebFactors_length]; omega
  have hspec := factorCoeffs_spec (chebFactors (K:=K) d) G
  rw [←hd'] at hspec
  simp_rw [hspec,← factorProductMap_apply,← evalSum_apply]
  let M : K[X] →ₗ[K] K := (evalSum S).comp (factorProductMap (chebFactors d))
  let B := chebyshevTsequence K
  have hs : Submodule.span K (B '' Set.Iio (d*d))=degreeLT K (d*d) :=
    B.span_degreeLT (fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (B.ne_zero i)))
  have hle : Submodule.span K (B '' Set.Iio (d*d))≤M.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    change M (T K m)=0
    simpa [M] using cheb_factor_trace_zero S card roots hd heven hm
  have hmem : G∈degreeLT K (d*d) :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hg))
  rw [←hs] at hmem
  exact hle hmem

end
end RKResearch.Certified.Graded.SquareCircuit
