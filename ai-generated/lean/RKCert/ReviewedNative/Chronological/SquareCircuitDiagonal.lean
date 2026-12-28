module

public import RKCert.ReviewedNative.Chronological.TriangularPrimary
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! A causal diagonalization theorem, independent of the square circuit.
Spectral polynomials give a lower triangular eigenbasis for any lower
triangular matrix with distinct diagonal entries. -/

namespace RKResearch.Certified.Graded.SquareCircuit

open Matrix Polynomial
open RKResearch.Certified
open scoped Classical
noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]

theorem lower_aeval (A : Matrix ι ι K) (hA : A.IsLowerTriangular) (p : K[X]) :
    (aeval A p).IsLowerTriangular :=
  blockTriangular_aeval A (fun i : ι => (show ιᵒᵈ from i)) hA p

/-- Evaluating polynomials commutes with the diagonal of lower
triangular matrices. -/
theorem lower_aeval_diag (A : Matrix ι ι K) (hA : A.IsLowerTriangular)
    (p : K[X]) (i : ι) : (aeval A p) i i=p.eval (A i i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Matrix.add_apply,eval_add,hp,hq]
  | monomial n a =>
    rw [aeval_monomial,eval_monomial]
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    rw [Matrix.smul_apply,smul_eq_mul]
    have h := congrFun (lower_diag_pow A hA n) i
    simpa only [diag_apply,Pi.pow_apply] using congrArg (fun x : K => a*x) h

def eigenPolynomial (A : Matrix ι ι K) (j : ι) : K[X] :=
  ∏ k ∈ Finset.univ.erase j, (X-C (A k k))

def eigenFrame (A : Matrix ι ι K) : Matrix ι ι K :=
  fun i j => (aeval A (eigenPolynomial A j)) i j

theorem eigenFrame_lower (A : Matrix ι ι K) (hA : A.IsLowerTriangular) :
    (eigenFrame A).IsLowerTriangular := by
  intro i j hij
  exact lower_aeval A hA (eigenPolynomial A j) hij

theorem eigenFrame_diag_ne (A : Matrix ι ι K) (hA : A.IsLowerTriangular)
    (distinct : Function.Injective fun i => A i i) (j : ι) :
    eigenFrame A j j≠0 := by
  unfold eigenFrame
  rw [lower_aeval_diag A hA, eigenPolynomial, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  simp only [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (distinct he.symm))

theorem eigenFrame_det_unit (A : Matrix ι ι K) (hA : A.IsLowerTriangular)
    (distinct : Function.Injective fun i => A i i) : IsUnit (eigenFrame A).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [det_of_isLowerTriangular _ (eigenFrame_lower A hA)]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => eigenFrame_diag_ne A hA distinct j)

theorem lower_charpoly (A : Matrix ι ι K) (hA : A.IsLowerTriangular) :
    A.charpoly=∏ j, (X-C (A j j)) := by
  rw [← charpoly_transpose A, charpoly_of_isUpperTriangular Aᵀ hA.transpose]
  rfl

theorem eigenPolynomial_kill (A : Matrix ι ι K) (hA : A.IsLowerTriangular)
    (j : ι) : A * aeval A (eigenPolynomial A j) =
      (A j j) • aeval A (eigenPolynomial A j) := by
  have h : (X-C (A j j))*eigenPolynomial A j=A.charpoly := by
    rw [lower_charpoly A hA,eigenPolynomial]
    exact Finset.mul_prod_erase (Finset.univ : Finset ι) (fun k => (X:K[X])-C (A k k)) (Finset.mem_univ j)
  have hz := congrArg (aeval A) h
  rw [map_mul,map_sub,aeval_X,aeval_C,aeval_self_charpoly,sub_mul] at hz
  rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at hz
  exact sub_eq_zero.mp hz

theorem eigenFrame_action (A : Matrix ι ι K) (hA : A.IsLowerTriangular) :
    A*eigenFrame A=eigenFrame A*diagonal A.diag := by
  ext i j
  have h := congrFun (congrFun (eigenPolynomial_kill A hA j) i) j
  rw [Matrix.mul_diagonal]
  simpa only [Matrix.mul_apply,eigenFrame,Matrix.smul_apply,smul_eq_mul,diag_apply,mul_comm] using h

theorem eigenFrame_inv_lower (A : Matrix ι ι K) (hA : A.IsLowerTriangular)
    (distinct : Function.Injective fun i=>A i i) :
    (eigenFrame A)⁻¹.IsLowerTriangular := by
  let _ := (eigenFrame A).invertibleOfIsUnitDet (eigenFrame_det_unit A hA distinct)
  exact Matrix.blockTriangular_inv_of_blockTriangular (eigenFrame_lower A hA)

/-- The lower triangular frame diagonalizes A without destroying the
strict lower-triangularity of any other causal matrix. -/
theorem causal_diagonalize (A B : Matrix ι ι K) (hA : A.IsLowerTriangular)
    (hB : ∀ i j, i≤j → B i j=0)
    (distinct : Function.Injective fun i=>A i i) :
    ∃ P : Matrix ι ι K, IsUnit P.det ∧ P.IsLowerTriangular ∧ P⁻¹.IsLowerTriangular ∧
      P⁻¹*A*P=diagonal A.diag ∧ ∀ i j, i≤j → (P⁻¹*B*P) i j=0 := by
  let P := eigenFrame A
  have hP := eigenFrame_lower A hA
  have hdet := eigenFrame_det_unit A hA distinct
  have hPi := eigenFrame_inv_lower A hA distinct
  refine ⟨P,hdet,hP,hPi,?_,?_⟩
  · rw [mul_assoc,eigenFrame_action A hA,←mul_assoc,Matrix.nonsing_inv_mul _ hdet,one_mul]
  · have hb : B.IsLowerTriangular := fun i j h=>hB i j h.le
    have htri := (hPi.mul hb).mul hP
    intro i j hij
    rcases hij.lt_or_eq with h|rfl
    · exact htri h
    · have hd := congrFun (lower_diag_mul (hPi.mul hb) hP) i
      rw [lower_diag_mul hPi hb] at hd
      simpa [hB i i le_rfl] using hd

end
end RKResearch.Certified.Graded.SquareCircuit
