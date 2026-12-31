module
public import RKCert.ReviewedNative.PolynomialTrackingTerminalGram
public import RKCert.ReviewedNative.ContinuousMomentSolve

@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open Polynomial Matrix Filter
open RKCert.ReviewedNative.FiniteGaussianNodalLift
open RKCert.ReviewedNative.ContinuousMomentSolve
open RKResearch.Certified.Graded.HankelPaidMonicBasis
open scoped BigOperators Matrix Topology
noncomputable section

/-- The parameter tends to zero, while the auxiliary prescribed roots
are -(j+1)/t. -/
def terminalWeight (e : ℕ) (t : ℝ) : ℝ[X] :=
  X * ∏ j ∈ Finset.range e, (1+C (t/((j+1:ℕ):ℝ))*X)

theorem terminalWeight_zero (e : ℕ) : terminalWeight e 0 = X := by
  simp [terminalWeight]

/-- Every fixed moment of the parameterized weight is continuous. -/
theorem terminalWeight_moment_continuous (J : ℝ[X] →ₗ[ℝ] ℝ)
    (e : ℕ) (F : ℝ[X]) : Continuous (fun t => J (terminalWeight e t*F)) := by
  induction e generalizing F with
  | zero => simpa [terminalWeight] using continuous_const (y := J (X*F))
  | succ e ih =>
    have eq (t : ℝ) : J (terminalWeight (e+1) t*F) =
        J (terminalWeight e t*F)+(t/((e+1:ℕ):ℝ))*J (terminalWeight e t*(X*F)) := by
      have h : terminalWeight (e+1) t =
          terminalWeight e t*(1+C (t/((e+1:ℕ):ℝ))*X) := by
        simp only [terminalWeight,Finset.prod_range_succ,mul_assoc]
      rw [h,show terminalWeight e t*(1+C (t/((e+1:ℕ):ℝ))*X)*F =
        terminalWeight e t*F+C (t/((e+1:ℕ):ℝ))*(terminalWeight e t*(X*F)) by ring,
        map_add,←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
    simp_rw [eq]
    exact (ih F).add ((continuous_id.div_const _).mul (ih (X*F)))

def terminalFunctional (p e : ℕ) (t : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  weighted (truncMass p) (terminalWeight e t)

def terminalCoefficients (p e d : ℕ) (t : ℝ) : Fin d→ℝ :=
  (hankel (terminalFunctional p e t) d)⁻¹ *ᵥ
    (fun i : Fin d => -terminalFunctional p e t (X^(i.val+d)))

def terminalResidual (p e d : ℕ) (t : ℝ) : ℝ[X] :=
  monicResidual (terminalCoefficients p e d t)

theorem terminalResidual_spec (p e d : ℕ) (t : ℝ) :
    (terminalResidual p e d t).Monic ∧ (terminalResidual p e d t).natDegree=d :=
  monicResidual_spec _

/-- The literal parameterized residual is continuous at every fixed
evaluation point and satisfies its orthogonality equations near zero. -/
theorem terminalResidual_local (p e d : ℕ) (hpd : 2*d≤p) :
    (∀ x : ℝ, ContinuousAt (fun t => (terminalResidual p e d t).eval x) 0) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ Q : ℝ[X], Q.natDegree<d →
      terminalFunctional p e t (terminalResidual p e d t*Q)=0 := by
  let A (t : ℝ) := hankel (terminalFunctional p e t) d
  let b (t : ℝ) (i : Fin d) := -terminalFunctional p e t (X^(i.val+d))
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    simp only [A,hankel_apply,terminalFunctional,weighted_apply]
    exact terminalWeight_moment_continuous _ e _
  have hb : Continuous b := by
    apply continuous_pi
    intro i
    exact (terminalWeight_moment_continuous (truncMass p) e (X^(i.val+d))).neg
  have hd : (A 0).det≠0 := by
    change (hankel (terminalFunctional p e 0) d).det≠0
    rw [terminalFunctional,terminalWeight_zero]
    exact det_ne_zero_of_square_pos _ _ (terminal_gram_square_pos p d hpd)
  obtain ⟨hc,hs⟩ := continuous_solve A b 0 hA.continuousAt hb.continuousAt hd
  change ContinuousAt (terminalCoefficients p e d) 0 at hc
  constructor
  · intro x
    have ee (t : ℝ) : (terminalResidual p e d t).eval x =
        x^d + terminalCoefficients p e d t ⬝ᵥ (fun j : Fin d=>x^j.val) := by
      simp [terminalResidual,monicResidual,dotProduct,eval_finsetSum]
    simp_rw [ee]
    have cc : Continuous (fun a : Fin d→ℝ => x^d + a ⬝ᵥ (fun j : Fin d => x^j.val)) :=
      continuous_const.add (continuous_id.dotProduct continuous_const)
    exact cc.continuousAt.comp hc
  · filter_upwards [hs] with t ht
    apply orthogonal_of_monomials
    exact monicResidual_orthogonal _ _ ht

/-- At zero the explicit solution agrees with the limiting problem; no
uniqueness argument is required. -/
theorem terminalResidual_zero_roots (p e : ℕ) (hp : 3≤p) :
    let P := terminalResidual p e (p/2) 0
    P.Splits ∧ P.roots.Nodup ∧ P.eval 0≠0 := by
  let P := terminalResidual p e (p/2) 0
  have ⟨hm,hd⟩ := terminalResidual_spec p e (p/2) 0
  have ho := (terminalResidual_local p e (p/2) (by omega)).2.self_of_nhds
  have orth (Q : ℝ[X]) (hq : Q.natDegree<p/2) :
      weighted (truncMass p) X (P*Q)=0 := by
    simpa only [terminalFunctional,terminalWeight_zero,P] using ho Q hq
  obtain ⟨hs,hn⟩ := RKCert.ReviewedNative.PositiveMomentQuadratic.real_splits
    _ P _ hm.ne_zero hd (terminal_gram_square_pos p (p/2) (by omega)) orth
  refine ⟨hs,hn,?_⟩
  by_cases even : p=2*(p/2)
  · apply terminal_limit_no_zero_even (p/2) (by omega) P hm hd
    intro Q hQ
    simpa only [←even] using orth Q hQ
  · exact terminal_limit_no_zero_odd p (p/2) (by omega) P hm.ne_zero hd orth

end
end RKResearch.Certified.PolynomialTracking
