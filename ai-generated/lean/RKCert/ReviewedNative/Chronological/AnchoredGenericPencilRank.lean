module

public import RKCert.ReviewedNative.Chronological.AffineLeadingRank
public import RKCert.ReviewedNative.Chronological.TranslatedChainStarts
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPencil
import Mathlib.Algebra.Polynomial.Degree.Operations

public section

/-! # The paid dimension bound for the terminal primitive pencil -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse
open scoped Matrix

/-- The generic primitive pencil nullity cannot exceed the
nullity of its coefficient of highest degree. -/
theorem rationalPencilKernel_finrank_le {K κ ι : Type*} [Field K] [Fintype κ] [Fintype ι]
    (T D : Matrix κ ι K) :
    finrank (RatFunc K) (rationalPencilKernel T D 0) ≤ finrank K D.mulVecLin.ker := by
  classical
  let A : Matrix κ ι (Polynomial K) := Matrix.of fun i j => C (T i j) - X * C (D i j)
  have deg (i : κ) (j : ι) : (A i j).natDegree ≤ if i ∈ (Finset.univ : Finset κ) then 1 else 0 := by
    change (C (T i j) - X * C (D i j)).natDegree ≤ _
    rw [ite_eq_left (Finset.mem_univ i)]
    have h : (X * C (D i j)).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    exact (natDegree_sub_le_of_le (m := 1) (by simp) h).trans_eq (max_self _)
  have lead : affineLeading A Finset.univ = -D := by
    ext i j
    simp [A, affineLeading]
  have affineEq : A.map (algebraMap (Polynomial K) (RatFunc K)) =
      T.map (algebraMap K (RatFunc K)) -
        (RatFunc.X : RatFunc K) • D.map (algebraMap K (RatFunc K)) := by
    ext i j
    simp [A, RatFunc.algebraMap_eq_C, smul_eq_mul]
    exact mul_comm _ _
  have affineLin : (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin =
      rationalRead T - (RatFunc.X + algebraMap K (RatFunc K) 0) • rationalRead D := by
    rw [affineEq, map_zero, add_zero]
    apply LinearMap.ext
    intro v
    simp only [Matrix.mulVecLin_apply, rationalRead, Matrix.sub_mulVec, Matrix.smul_mulVec,
      LinearMap.sub_apply, LinearMap.smul_apply]
  have kerEq : (A.map (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker =
      rationalPencilKernel T D 0 := by
    apply Submodule.ext
    intro v
    rw [affineLin, mem_rationalPencilKernel, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, sub_eq_zero]
  have leadingKer : (-D).mulVecLin.ker = D.mulVecLin.ker := by
    apply Submodule.ext
    intro v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.neg_mulVec, neg_eq_zero]
  have h := rational_nullity_le_affineLeading A Finset.univ deg
  rw [kerEq, lead, leadingKer] at h
  exact h

/-- The supported primitive kernel has exactly `g` dimensions at the
terminal cut; no additional primitive directions appear generically. -/
theorem ResidualBand.first_deficient_rational_pencil_finrank
    {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ] {d g : ℕ}
    (P : ResidualBand K d g) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
      let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
      finrank (RatFunc K) (rationalPencilKernel T D 0) ≤ g := by
  classical
  intro T₀ C₀ e c short D T
  let P₀ := prefixPrimitive P.primitiveMatrix P.W c
  have ker : D.mulVecLin.ker = P₀.ker := by
    have eq : D.mulVecLin = L.toLinearMap.comp P₀ := by
      apply LinearMap.ext
      intro v
      change (L.toLinearMap.comp P₀).toMatrix' *ᵥ v = _
      exact LinearMap.toMatrix'_mulVec (L.toLinearMap.comp P₀) v
    rw [eq, LinearMap.ker_comp_of_ker_eq_bot P₀ (LinearMap.ker_eq_bot.mpr L.injective)]
  have h := (P.first_deficient_prefix_kernel tri origin top large near short).2
  change finrank K P₀.ker = g at h
  have size : finrank K D.mulVecLin.ker = g := by rw [ker, h]
  exact (rationalPencilKernel_finrank_le T D).trans_eq size

end RKResearch.Certified.Graded.Chronological
