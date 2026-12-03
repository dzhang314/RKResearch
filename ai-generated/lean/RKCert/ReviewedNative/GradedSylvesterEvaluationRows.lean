module

public import RKCert.ReviewedNative.GradedPaddedProjection
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
namespace RKResearch.Certified.PaddedProjection
open Polynomial Matrix
variable {K : Type*} [Field K] {m n : ℕ}

theorem shifted_column {p : K[X]} (hp : p.natDegree≤n) (j : Fin m) (i : Fin (m+n)) :
    (if (i:ℕ)∈Set.Icc (j:ℕ) ((j:ℕ)+n) then p.coeff ((i:ℕ)-(j:ℕ)) else 0)=
      (p*X^(j:ℕ)).coeff i := by
  rw [coeff_mul_X_pow']
  simp only [Set.mem_Icc]
  split_ifs with a b c
  · rfl
  · exact False.elim (b a.1)
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rfl

theorem read_coefficients (p : K[X]) (d : ℕ) (y : K) (fit : p.natDegree<d) :
    (∑i : Fin d,y^(i:ℕ)*p.coeff i)=p.eval y := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>y^k*p.coeff k) d,Polynomial.eval_eq_sum_range' fit]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem read_column {p : K[X]} (hp : p.natDegree≤n) (j : Fin m) (y : K) :
    (∑i : Fin (m+n),y^(i:ℕ)*(if (i:ℕ)∈Set.Icc (j:ℕ) ((j:ℕ)+n) then p.coeff ((i:ℕ)-(j:ℕ)) else 0))=
      p.eval y*y^(j:ℕ) := by
  simp_rw [shifted_column hp j]
  have deg : (p*X^(j:ℕ)).natDegree<m+n:=by
    exact (natDegree_mul_le.trans (Nat.add_le_add hp (natDegree_X_pow_le _))).trans_lt (by omega)
  rw [read_coefficients _ _ _ deg,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]

/-- Any common finite root annihilates every padded column by its
original evaluation row, including when both leading coefficients drop. -/
theorem evaluation_kills {f h : K[X]} (hf : f.natDegree≤m) (hh : h.natDegree≤n)
    {y : K} (fy : f.eval y=0) (hy : h.eval y=0) (j : Fin (m+n)) :
    (∑i : Fin (m+n),y^(i:ℕ)*sylvester f h m n i j)=0 := by
  induction j using Fin.addCases with
  | left j=>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    rw [read_column hh j,hy,zero_mul]
  | right j=>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    have deg : (f*X^(j:ℕ)).natDegree<m+n :=
      (natDegree_mul_le.trans (Nat.add_le_add hf (natDegree_X_pow_le _))).trans_lt (by omega)
    have col (i : Fin (m+n)) :
        (if (i:ℕ)∈Set.Icc (j:ℕ) ((j:ℕ)+m) then f.coeff ((i:ℕ)-(j:ℕ)) else 0)=
          (f*X^(j:ℕ)).coeff i := shifted_column hf j ⟨i.val,by omega⟩
    simp_rw [col]
    rw [read_coefficients _ _ _ deg,Polynomial.eval_mul,fy,zero_mul]

end RKResearch.Certified.PaddedProjection
