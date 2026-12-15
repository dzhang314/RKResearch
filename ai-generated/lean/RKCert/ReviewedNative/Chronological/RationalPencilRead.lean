module

public import RKCert.ReviewedNative.Chronological.AffineLeadingRank
public import RKCert.ReviewedNative.Chronological.TranslatedChainStarts
import Mathlib.Tactic.Ring

public section

/-! # Constant reads on an affine rational pencil

Keeping a read among the constant rows transports leading kernel
bounds to the rational pencil, including injectivity on each
translated primitive kernel. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial
open scoped Matrix

variable {K ι κ η : Type*} [Field K] [Fintype ι]

/-- The two read blocks, in their original row coordinates. -/
def pencilRowStack {R : Type*} (B : Matrix κ ι R) (C : Matrix η ι R) : Matrix (κ ⊕ η) ι R :=
  Matrix.of (Sum.elim B C)

omit [Fintype ι] in
@[simp] theorem pencilRowStack_inl {R : Type*} (B : Matrix κ ι R) (C : Matrix η ι R) (i : κ) (j : ι) :
    pencilRowStack B C (.inl i) j = B i j := by rw [pencilRowStack]; rfl

omit [Fintype ι] in
@[simp] theorem pencilRowStack_inr {R : Type*} (B : Matrix κ ι R) (C : Matrix η ι R) (i : η) (j : ι) :
    pencilRowStack B C (.inr i) j = C i j := by rw [pencilRowStack]; rfl

private theorem pencilRowStack_mulVec (B : Matrix κ ι K) (C : Matrix η ι K) (v : ι → K) :
    (pencilRowStack B C).mulVecLin v = Sum.elim (B.mulVecLin v) (C.mulVecLin v) := by
  funext i
  cases i <;> rfl

theorem pencilRowStack_ker (B : Matrix κ ι K) (C : Matrix η ι K) :
    (pencilRowStack B C).mulVecLin.ker = B.mulVecLin.ker ⊓ C.mulVecLin.ker := by
  apply Submodule.ext
  intro v
  simp only [Submodule.mem_inf, LinearMap.mem_ker, pencilRowStack_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩
  · rintro ⟨h,k⟩
    funext i
    rcases i with i | i
    · exact congrFun h i
    · exact congrFun k i

theorem rationalRead_pencilRowStack_ker (B : Matrix κ ι K) (C : Matrix η ι K) :
    (rationalRead (pencilRowStack B C)).ker = (rationalRead B).ker ⊓ (rationalRead C).ker := by
  let τ := algebraMap K (RatFunc K)
  have q : (pencilRowStack B C).map τ = pencilRowStack (B.map τ) (C.map τ) := by
    ext i j
    cases i <;> rfl
  change ((pencilRowStack B C).map τ).mulVecLin.ker = _
  rw [q,pencilRowStack_ker]

private theorem affine_read_degree (a b : K) : (C a - X * C b).natDegree ≤ 1 := by
  have h : (X * C b).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  exact (natDegree_sub_le_of_le (m := 1) (by simp) h).trans_eq (max_self _)

/-- The dimension of the rational pencil kernel left invisible to
a fixed constant read is bounded by the same leading joint kernel. -/
theorem rationalPencil_jointKernel_finrank_le [Fintype κ] [Fintype η]
    (P : Matrix η ι K) (T D : Matrix κ ι K) (a : K) :
    finrank (RatFunc K) (rationalPencilKernel T D a ⊓ (rationalRead P).ker :
      Submodule (RatFunc K) (ι → RatFunc K)) ≤
    finrank K (D.mulVecLin.ker ⊓ P.mulVecLin.ker : Submodule K (ι → K)) := by
  classical
  let B : Matrix κ ι K[X] := Matrix.of fun i j => C (T i j - a*D i j) - X*C (D i j)
  let A := pencilRowStack B (P.map C)
  let R : Finset (κ ⊕ η) := Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩
  have iMem (i : κ) : Sum.inl i ∈ R := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have iMiss (i : η) : Sum.inr i ∉ R := by
    intro h
    obtain ⟨_,_,eq⟩ := Finset.mem_map.mp h
    cases eq
  have degree (i : κ ⊕ η) (j : ι) :
      (A i j).natDegree ≤ if i ∈ R then 1 else 0 := by
    rcases i with i | i
    · simpa [A,B,iMem] using affine_read_degree (T i j - a*D i j) (D i j)
    · simp [A,iMiss]
  have lead : affineLeading A R = pencilRowStack (-D) P := by
    ext i j
    rcases i with i | i
    · simp [affineLeading,A,B,iMem]
    · simp [affineLeading,A,iMiss]
  let z : RatFunc K := RatFunc.X
  let τ := algebraMap K (RatFunc K)
  have lift : A.map (algebraMap (Polynomial K) (RatFunc K)) =
      pencilRowStack (T.map τ - (z + τ a) • D.map τ) (P.map τ) := by
    ext i j
    rcases i with i | i
    · simp [A,B,z,τ,RatFunc.algebraMap_eq_C,smul_eq_mul]
      ring
    · simp [A,τ]
  have prim : ((T.map τ - (z + τ a) • D.map τ).mulVecLin).ker = rationalPencilKernel T D a := by
    apply Submodule.ext
    intro v
    rw [mem_rationalPencilKernel,LinearMap.mem_ker]
    simp only [rationalRead,z,τ,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.smul_mulVec,sub_eq_zero]
  have neg : (-D).mulVecLin.ker = D.mulVecLin.ker := by
    apply Submodule.ext
    intro v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.neg_mulVec, neg_eq_zero]
  have h := rational_nullity_le_affineLeading A R degree
  rw [lift,lead,pencilRowStack_ker,pencilRowStack_ker,prim,neg] at h
  exact h

/-- A visible leading kernel stays visible generically, without
assuming the clock and primitive quotient reads are surjective. -/
theorem rationalPencil_disjoint_read [Fintype κ] [Fintype η]
    (P : Matrix η ι K) (T D : Matrix κ ι K) (a : K)
    (visible : Disjoint D.mulVecLin.ker P.mulVecLin.ker) :
    Disjoint (rationalPencilKernel T D a) (rationalRead P).ker := by
  apply disjoint_iff.mpr
  apply Submodule.finrank_eq_zero.mp
  have h := rationalPencil_jointKernel_finrank_le P T D a
  rw [visible.eq_bot,finrank_bot] at h
  exact Nat.eq_zero_of_le_zero h

/-- An intersection of two constant kernels which is zero over the
ground field also vanishes over the rational field. -/
theorem rationalRead_disjoint_read [Fintype κ] [Fintype η]
    (P : Matrix η ι K) (D : Matrix κ ι K)
    (visible : Disjoint D.mulVecLin.ker P.mulVecLin.ker) :
    Disjoint (rationalRead D).ker (rationalRead P).ker := by
  apply Submodule.disjoint_def.mpr
  intro v hv hp
  apply Submodule.disjoint_def.mp (rationalPencil_disjoint_read P 0 D 0 visible) v ?_ hp
  apply (mem_rationalPencilKernel 0 D 0 v).mpr
  rw [LinearMap.mem_ker.mp hv,smul_zero]
  simp [rationalRead]

end RKResearch.Certified.Graded.Chronological
