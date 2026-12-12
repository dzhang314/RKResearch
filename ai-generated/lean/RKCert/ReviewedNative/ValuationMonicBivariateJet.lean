module

public import RKCert.ReviewedNative.ValuationFiniteImplicitJet
public import RKCert.ReviewedNative.ValuationBivariateSecondHasse
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite implicit coefficients for X+X²A(X)+YB(X,Y).
An exact signed bump changes one chosen coefficient and leaves
all earlier coefficients unchanged. No coefficient is printed
or evaluated by the proof and no derivative is inverted. -/
namespace RKResearch.Certified.ValuationFiniteJet
open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def monicBivariateCurve (A : R[X]) (B : BiPoly R) (z : R[X]) : R[X] :=
  z+z^2*A.comp z+X*(B.eval₂ (compRingHom z) X)

private theorem comp_difference_factor (p z t : R[X]) : z-t∣p.comp z-p.comp t := by
  obtain ⟨q,read,_⟩:=divided_difference (p.map (C : R→+*R[X])) t
  refine ⟨q.eval z,?_⟩
  simpa only [eval_map,Polynomial.comp] using read z

private theorem bivar_curve_difference_factor (p : BiPoly R) (z t : R[X]) :
    z-t∣p.eval₂ (compRingHom z) X-p.eval₂ (compRingHom t) X := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add,eval₂_add,add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n q =>
    simp only [eval₂_monomial,coe_compRingHom_apply,←sub_mul]
    exact (comp_difference_factor q z t).mul_right _

/-- Once both inner points have zero constant term, all nonlinear
contributions to a diagonal bump acquire one extra formal X. -/
theorem monic_bivariate_curve_tail (A : R[X]) (B : BiPoly R) (z t : R[X]) (n : ℕ)
    (hz : (X:R[X])∣z) (ht : (X:R[X])∣t) (hΔ : (X:R[X])^n∣t-z) :
    (X:R[X])^(n+1)∣monicBivariateCurve A B t-monicBivariateCurve A B z-(t-z) := by
  obtain ⟨a,ha⟩:=hz
  obtain ⟨b,hb⟩:=ht
  obtain ⟨k,hk⟩:=hΔ
  obtain ⟨c,hc⟩:=comp_difference_factor A t z
  obtain ⟨e,he⟩:=bivar_curve_difference_factor B t z
  refine ⟨k*((a+b)*A.comp t+X*a^2*c+e),?_⟩
  calc
    _=(t-z)*(t+z)*A.comp t+z^2*(A.comp t-A.comp z)+
        X*(B.eval₂ (compRingHom t) X-B.eval₂ (compRingHom z) X) := by
      simp only [monicBivariateCurve]
      ring
    _=_ := by
      rw [hc,he,hk,ha,hb,pow_succ (X:R[X]) n]
      ring

theorem monic_bivariate_bump (A : R[X]) (B : BiPoly R) (z : R[X]) (c : R)
    (n i : ℕ) (hn : 0<n) (hi : i≤n) (hz : z.coeff 0=0) :
    (monicBivariateCurve A B (z+C c*X^n)).coeff i=
      (monicBivariateCurve A B z).coeff i+(if i=n then c else 0) := by
  let t:=z+C c*X^n
  have ht : t.coeff 0=0 := by
    simp only [t,coeff_add,coeff_C_mul_X_pow,hz,ite_eq_right (Nat.ne_of_lt hn),zero_add]
  have diff : t-z=C c*X^n := by
    unfold t
    ring
  have step : (X:R[X])^n∣t-z := ⟨C c,by rw [diff,mul_comm]⟩
  have hfit:=monic_bivariate_curve_tail A B z t n (X_dvd_iff.mpr hz) (X_dvd_iff.mpr ht) step
  have zero := X_pow_dvd_iff.mp hfit i (Nat.lt_succ_of_le hi)
  simp only [coeff_sub,diff,coeff_C_mul_X_pow] at zero
  change (monicBivariateCurve A B t).coeff i=_
  linear_combination zero

/-- A constructive finite jet. The correction at step n+1 is
minus the coefficient n+1 of the previous normalized curve. -/
noncomputable def monicBivariateJet (A : R[X]) (B : BiPoly R) : ℕ→R[X]
  | 0=>0
  | n+1=>
    let z:=monicBivariateJet A B n
    let c:=-(monicBivariateCurve A B z).coeff (n+1)
    z+C c*X^(n+1)

theorem monic_bivariate_jet_prefix (A : R[X]) (B : BiPoly R) (n : ℕ) :
    (monicBivariateJet A B n).coeff 0=0 ∧
      ∀ i≤n,(monicBivariateCurve A B (monicBivariateJet A B n)).coeff i=0 := by
  induction n with
  | zero =>
    constructor
    · simp [monicBivariateJet]
    · intro i hi
      have ei : i=0 := Nat.le_zero.mp hi
      subst i
      simp [monicBivariateJet,monicBivariateCurve]
  | succ n ih =>
    let z:=monicBivariateJet A B n
    let c:=-(monicBivariateCurve A B z).coeff (n+1)
    have h0 : z.coeff 0=0 := ih.1
    have hn : 0<n+1 := Nat.zero_lt_succ n
    constructor
    · change (z+C c*X^(n+1)).coeff 0=0
      simp only [coeff_add,coeff_C_mul_X_pow,h0,ite_eq_right (Nat.ne_of_lt hn),zero_add]
    · intro i hi
      change (monicBivariateCurve A B (z+C c*X^(n+1))).coeff i=0
      rw [monic_bivariate_bump A B z c (n+1) i hn hi h0]
      by_cases eq : i=n+1
      · rw [ite_eq_left eq,eq]
        simp [c]
      · rw [ite_eq_right eq,add_zero]
        exact ih.2 i (by omega)

theorem monic_bivariate_jet_dvd (A : R[X]) (B : BiPoly R) (n : ℕ) :
    (X:R[X])^(n+1)∣monicBivariateCurve A B (monicBivariateJet A B n) := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  exact (monic_bivariate_jet_prefix A B n).2 i (Nat.lt_succ_iff.mp hi)

end RKResearch.Certified.ValuationFiniteJet
