module
public import RKCert.ReviewedNative.PositiveMomentQuadratic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
namespace RKCert.ReviewedNative.PositiveMomentQuadratic
open Polynomial

/-- A monic orthogonal polynomial for a truncated positive Gram form
has only simple real roots. No sign constraint on the next moment is
needed: every nonreal conjugate pair would give a strictly positive
quadratic factor, contradicting orthogonality against the quotient. -/
theorem real_splits (J : ℝ[X] →ₗ[ℝ] ℝ) (P : ℝ[X]) (d : ℕ)
    (hp : P ≠ 0) (hd : P.natDegree = d)
    (pos : ∀ Q : ℝ[X], Q ≠ 0 → Q.natDegree < d → 0 < J (Q^2))
    (orth : ∀ Q : ℝ[X], Q.natDegree < d → J (P*Q) = 0) :
    P.Splits ∧ P.roots.Nodup := by
  refine ⟨?_, roots_nodup J P d hp hd pos orth⟩
  apply Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _)
  intro z hz
  have hzero : aeval z P = 0 := (mem_rootSet.mp hz).2
  have hi : z.im = 0 := by
    by_contra h
    have hdiv := P.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hzero h
    have form : (X-C z.re)^2+C (z.im^2) =
        (X^2-C (2*z.re)*X+C (‖z‖^2) : ℝ[X]) := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp only [map_add,map_mul,map_pow,map_ofNat]
      ring
    exact no_nonnegative_quadratic J P d hp hd pos orth z.re (z.im^2)
      (sq_nonneg _) (form.symm ▸ hdiv)
  refine ⟨z.re,?_⟩
  change (z.re : ℂ) = z
  rw [←Complex.re_add_im z,hi]
  simp

end RKCert.ReviewedNative.PositiveMomentQuadratic
