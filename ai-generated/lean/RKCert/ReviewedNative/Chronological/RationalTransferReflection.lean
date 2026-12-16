module

public import RKCert.ReviewedNative.Chronological.RationalProperLeadingMatrix
import Lean.Elab.Tactic.Omega

public section

/-! # A unit leading transfer reflects regularity

No adjugate or formal series inverse is needed. If a row had a
pole, scale it to degree zero and apply the nonzero residue of
that normalized row to the unit residue of the transfer. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix
open scoped BigOperators

variable {K β : Type*} [Field K] [Fintype β] [DecidableEq β]

private theorem ratFunc_intDegree_inv_X_pow (n : ℕ) :
    (((RatFunc.X : RatFunc K)⁻¹)^n).intDegree = -(n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
      (inv_ne_zero RatFunc.X_ne_zero),ih,RatFunc.intDegree_inv,RatFunc.intDegree_X]
    omega

/-- A rational row has no pole if its product by a regular matrix
with unit residue has no pole. -/
theorem regularMappedResidue_reflect_regular
    (G : Matrix β β (RatFunc K)) (regG : ∀ i j, (G i j).intDegree ≤ 0)
    (unit : IsUnit (G.map infinityResidue))
    (v : β → RatFunc K) (output : v ᵥ* G ∈ regularRationalRows K β) :
    v ∈ regularRationalRows K β := by
  apply (mem_regularRationalRows _).mpr
  classical
  by_contra! fail
  obtain ⟨j,hj⟩ := fail
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => (v i).intDegree)
    ⟨j,Finset.mem_univ _⟩
  let d := (v i).intDegree
  have positive : 0 < d := hj.trans_le (hmax j (Finset.mem_univ _))
  let scale := ((RatFunc.X : RatFunc K)⁻¹)^d.toNat
  have dscale : scale.intDegree = -d := by
    dsimp only [scale]
    rw [ratFunc_intDegree_inv_X_pow,Int.toNat_of_nonneg positive.le]
  have scale0 : scale ≠ 0 := pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
  have regular (j : β) : (scale*v j).intDegree ≤ 0 := by
    by_cases z : v j=0
    · simp [z]
    · rw [RatFunc.intDegree_mul scale0 z,dscale]
      have h := hmax j (Finset.mem_univ _)
      change (v j).intDegree ≤ d at h
      omega
  let u : β → K := fun j => infinityResidue (scale*v j)
  have product : u ᵥ* G.map infinityResidue = 0 := by
    funext j
    let f : β → RatFunc K := fun k => (scale*v k)*G k j
    have eq : scale*(v ᵥ* G) j = ∑ k, f k := by
      change scale*(∑ k, v k*G k j) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)
    have regf (k) : (f k).intDegree ≤ 0 :=
      rational_intDegree_mul_le_of_nonneg le_rfl (regular k) (regG k j)
    have belowScale : rationalGrowthBelow scale 0 := Or.inr (by rw [dscale]; omega)
    have below : rationalGrowthBelow (scale*(v ᵥ* G) j) 0 :=
      belowScale.mul ((mem_regularRationalRows _).mp output j)
    have res0 := infinityResidue_eq_zero_of_below below
    rw [eq,(infinityResidue_sum Finset.univ f (fun k _ => regf k)).2] at res0
    rw [Pi.zero_apply,Matrix.vecMul,dotProduct]
    change (∑ k, infinityResidue (scale*v k) * infinityResidue (G k j)) = 0
    rw [← res0]
    exact Finset.sum_congr rfl (fun k _ => (infinityResidue_mul (regular k) (regG k j)).symm)
  have u0 : u=0 := (Matrix.vecMul_injective_iff_isUnit.mpr unit) (by simpa only [Matrix.zero_vecMul] using product)
  have vi0 : v i ≠ 0 := by
    intro z
    change (v i).intDegree > 0 at positive
    rw [z,RatFunc.intDegree_zero] at positive
    omega
  have highest : (scale*v i).intDegree=0 := by
    rw [RatFunc.intDegree_mul scale0 vi0,dscale]
    exact neg_add_cancel d
  exact infinityResidue_ne_zero_of_degree_zero (mul_ne_zero scale0 vi0) highest (congrFun u0 i)

/-- Because parameter translation preserves growth, the same
reflection applies to the twisted transfer. -/
theorem rationalRowShift_reflect_regular
    (G : Matrix β β (RatFunc K)) (regG : ∀ i j, (G i j).intDegree ≤ 0)
    (unit : IsUnit (G.map infinityResidue))
    (v : β → RatFunc K) (output : rationalRowShift G v ∈ regularRationalRows K β) :
    v ∈ regularRationalRows K β := by
  have reg := regularMappedResidue_reflect_regular G regG unit
    (parameterShift (1:K) ∘ v) (by simpa only [rationalRowShift_apply] using output)
  exact (mem_regularRationalRows _).mpr fun i =>
    by simpa only [Function.comp_apply,parameterShift_intDegree] using (mem_regularRationalRows _).mp reg i

/-- In a regular-error transfer with unit residue, the zero-clock
rows are regular, not merely subject to a quadratic cap. -/
theorem rational_zeroClock_rows_regular
    {ι : Type*} (clk : ι → K) (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree ≤ 0) (unit : IsUnit (regularTransferLeading G))
    (shift : ∀ i, rationalRowShift G (U i) - clk i • U i ∈ regularRationalRows K β)
    (i : ι) (zero : clk i=0) : U i ∈ regularRationalRows K β := by
  have lead : regularTransferLeading G = G.map infinityResidue :=
    Matrix.ext fun i j => regularTransferLeading_apply G i j
  rw [lead] at unit
  exact rationalRowShift_reflect_regular G regG unit _ (by simpa only [zero,zero_smul,sub_zero] using shift i)

end RKResearch.Certified.Graded.Chronological
