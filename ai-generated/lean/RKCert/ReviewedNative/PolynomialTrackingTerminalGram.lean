module
public import RKCert.ReviewedNative.UnitBetaSquareMass
public import RKCert.ReviewedNative.PolynomialTrackingTerminalCubic
public import RKCert.ReviewedNative.FiniteGaussianNodalLift
public import RKCert.ReviewedNative.HankelPaidMonicBasis
public import RKCert.ReviewedNative.PositiveMomentRealRoots

@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open Polynomial
open RKCert.ReviewedNative.UnitBetaSquareMass
open RKCert.ReviewedNative.FiniteGaussianNodalLift
open RKResearch.Certified.Graded.HankelPaidMonicBasis
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- The finite moment functional used in the terminal tracking rule. -/
def truncMass (p : ℕ) : K[X] →ₗ[K] K :=
  ∑ k ∈ Finset.range p, ((k+1 : ℕ) : K)⁻¹ • lcoeff K k

theorem truncMass_X_pow (p n : ℕ) :
    truncMass (K:=K) p (X^n) = truncMoment p n := by
  classical
  rw [truncMass]
  simp [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,coeff_X_pow,truncMoment,
    Finset.sum_ite_eq',mul_ite,mul_one,mul_zero]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Only moments below p are used when the integrand has degree below p. -/
theorem truncMass_eq_mass (p : ℕ) (P : K[X]) (hP : P.natDegree < p) :
    truncMass p P = mass P := by
  rw [P.as_sum_range_C_mul_X_pow,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkp : k<p := by have := Finset.mem_range.mp hk; omega
  rw [← Polynomial.smul_eq_C_mul,map_smul,map_smul,truncMass_X_pow,truncMoment,
    ite_eq_left hkp,mass_X_pow,Nat.cast_add,Nat.cast_one]

/-- At the cutoff itself the only omitted term is the highest monomial. -/
theorem truncMass_eq_mass_sub_top (p : ℕ) (P : K[X]) (hP : P.natDegree ≤ p) :
    truncMass p P = mass P - P.coeff p * ((p:K)+1)⁻¹ := by
  have hex := P.as_sum_range_C_mul_X_pow' (n:=p+1) (by omega)
  conv_lhs => rw [hex,map_sum,Finset.sum_range_succ]
  conv_rhs => congr
              · rw [hex,map_sum,Finset.sum_range_succ]
  have hz : truncMass p (C (P.coeff p)*X^p) = 0 := by
    rw [←Polynomial.smul_eq_C_mul,map_smul,truncMass_X_pow,truncMoment,ite_eq_right (lt_irrefl p),smul_zero]
  rw [hz,add_zero,←Polynomial.smul_eq_C_mul,map_smul,mass_X_pow,smul_eq_mul,add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro k hk
  rw [←Polynomial.smul_eq_C_mul,map_smul,map_smul,truncMass_X_pow,truncMoment,
    ite_eq_left (Finset.mem_range.mp hk),mass_X_pow,Nat.cast_add,Nat.cast_one]

/-- If the cutoff is strictly beyond 2d, zero is not a root of the
limiting polynomial. The proof uses positivity of the x² moment. -/
theorem terminal_limit_no_zero_odd (p d : ℕ) (hpd : 2*d<p)
    (P : K[X]) (hp : P ≠ 0) (hd : P.natDegree=d)
    (orth : ∀ Q : K[X], Q.natDegree<d → weighted (truncMass p) X (P*Q)=0) :
    P.eval 0 ≠ 0 := by
  intro hz
  obtain ⟨S,hS⟩ := (X_dvd_iff).mpr (by rw [coeff_zero_eq_eval_zero]; exact hz : P.coeff 0=0)
  have sn : S ≠ 0 := by intro h; exact hp (by rw [hS,h,mul_zero])
  have deg := hd
  rw [hS,natDegree_mul X_ne_zero sn,natDegree_X] at deg
  have sd : S.natDegree<d := by omega
  have ho := orth S sd
  rw [weighted_apply,hS,show X*(X*S*S)=X^2*S^2 by ring,truncMass_eq_mass] at ho
  · exact (ne_of_gt (by simpa [betaWeight] using mass_beta_square_pos (K:=K) 2 0 sn)) ho
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ sn),
      Polynomial.natDegree_pow,natDegree_X,Polynomial.natDegree_pow]
    omega

/-- The limiting shifted Gram form is positive on every nonzero square
of degree below d if 2d ≤ p. This proof is algebraic over ordered fields. -/
theorem terminal_gram_square_pos (p d : ℕ) (hpd : 2*d≤p)
    (Q : K[X]) (hQ : Q≠0) (hd : Q.natDegree<d) :
    0 < weighted (truncMass p) X (Q^2) := by
  rw [weighted_apply,truncMass_eq_mass]
  · simpa [betaWeight] using mass_beta_square_pos (K:=K) 1 0 hQ
  · rw [natDegree_mul X_ne_zero (pow_ne_zero _ hQ),natDegree_X,Polynomial.natDegree_pow]
    omega

/-- Existence of the monic limiting polynomial follows from the positive
Gram block and the existing monic residual solver. -/
theorem exists_terminal_limit (p d : ℕ) (hpd : 2*d≤p) :
    ∃ P : K[X], P.Monic ∧ P.natDegree=d ∧
      ∀ Q : K[X], Q.natDegree<d → weighted (truncMass p) X (P*Q)=0 := by
  let J : K[X] →ₗ[K] K := weighted (truncMass p) X
  obtain ⟨P,hm,hd,ho⟩ := exists_monic_residual J
    (det_ne_zero_of_square_pos J d (terminal_gram_square_pos p d hpd))
  exact ⟨P,hm,hd,orthogonal_of_monomials J P d ho⟩

/-- The real limiting polynomial has exactly d simple roots, despite the
truncation of the highest moment. -/
theorem exists_terminal_limit_real (p d : ℕ) (hpd : 2*d≤p) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree=d ∧ P.Splits ∧ P.roots.Nodup ∧
      ∀ Q : ℝ[X], Q.natDegree<d → weighted (truncMass p) X (P*Q)=0 := by
  obtain ⟨P,hm,hd,ho⟩ := exists_terminal_limit (K:=ℝ) p d hpd
  obtain ⟨hs,hn⟩ := RKCert.ReviewedNative.PositiveMomentQuadratic.real_splits
    (weighted (truncMass p) X) P d hm.ne_zero hd
    (terminal_gram_square_pos p d hpd) ho
  exact ⟨P,hm,hd,hs,hn,ho⟩

end
end RKResearch.Certified.PolynomialTracking
