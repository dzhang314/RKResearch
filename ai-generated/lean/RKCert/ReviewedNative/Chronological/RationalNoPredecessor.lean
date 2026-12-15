module

public import RKCert.ReviewedNative.Chronological.RationalReadKernelDimensions

public section

/-! # No predecessors for the rational common dead space

Use two entire states u and v. Only the primitive rows on u vary.
The transition read equates Tu and Qv, and the remaining constant
rows require v to be dead. The mixed leading kernel and a subspace
already inside the rational kernel have the same dimension. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module
open scoped Matrix

variable {K ι κ : Type*} [Field K] [Fintype ι]

private def pairCols {R : Type*} (A B : Matrix κ ι R) : Matrix κ (ι ⊕ ι) R :=
  Matrix.of fun i => Sum.elim (A i) (B i)

private theorem pairCols_read (A B : Matrix κ ι K) (w : ι ⊕ ι → K) :
    (pairCols A B).mulVecLin w =
      A.mulVecLin (w ∘ Sum.inl) + B.mulVecLin (w ∘ Sum.inr) := by
  funext i
  change (∑ j, pairCols A B i j * w j) = _
  rw [Fintype.sum_sum_type]
  rfl

private theorem pairCols_rationalRead (A B : Matrix κ ι K) (w : ι ⊕ ι → RatFunc K) :
    rationalRead (pairCols A B) w =
      rationalRead A (w ∘ Sum.inl) + rationalRead B (w ∘ Sum.inr) := by
  let τ := algebraMap K (RatFunc K)
  have eq : (pairCols A B).map τ = pairCols (A.map τ) (B.map τ) := by
    ext i j
    cases j <;> rfl
  change ((pairCols A B).map τ).mulVecLin w = _
  rw [eq,pairCols_read]

private theorem neg_read (A : Matrix κ ι K) (u : ι → K) :
    (-A).mulVecLin u = -A.mulVecLin u := Matrix.neg_mulVec u A

private theorem neg_rationalRead (A : Matrix κ ι K) (u : ι → RatFunc K) :
    rationalRead (-A) u = -rationalRead A u := by
  change ((-A).map (algebraMap K (RatFunc K))).mulVecLin u = _
  rw [Matrix.map_neg _ (map_neg (algebraMap K (RatFunc K))) A, neg_read]

private def pairConstants (Q T D : Matrix κ ι K) : Matrix (κ ⊕ (κ ⊕ κ)) (ι ⊕ ι) K :=
  pencilRowStack (pairCols T (-Q)) (pencilRowStack (pairCols 0 D) (pairCols 0 T))

private theorem leading_pair_iff (Q T D : Matrix κ ι K) (w : ι ⊕ ι → K) :
    w ∈ ((pairCols D 0).mulVecLin.ker ⊓ (pairConstants Q T D).mulVecLin.ker :
      Submodule K (ι ⊕ ι → K)) ↔
    w ∘ Sum.inl ∈ D.mulVecLin.ker ∧
      T.mulVecLin (w ∘ Sum.inl) = Q.mulVecLin (w ∘ Sum.inr) ∧
      w ∘ Sum.inr ∈ (D.mulVecLin.ker ⊓ T.mulVecLin.ker : Submodule K (ι → K)) := by
  simp only [pairConstants, pencilRowStack_ker, Submodule.mem_inf, LinearMap.mem_ker,
    pairCols_read, Matrix.mulVecLin_zero, LinearMap.zero_apply, add_zero, zero_add,
    neg_read, ← sub_eq_add_neg, sub_eq_zero]

private theorem rational_pair_iff (Q T D : Matrix κ ι K) (a : K) (w : ι ⊕ ι → RatFunc K) :
    w ∈ (rationalPencilKernel (pairCols T 0) (pairCols D 0) a ⊓
      (rationalRead (pairConstants Q T D)).ker : Submodule (RatFunc K) (ι ⊕ ι → RatFunc K)) ↔
    w ∘ Sum.inl ∈ rationalPencilKernel T D a ∧
      rationalRead T (w ∘ Sum.inl) = rationalRead Q (w ∘ Sum.inr) ∧
      w ∘ Sum.inr ∈ ((rationalRead D).ker ⊓ (rationalRead T).ker : Submodule (RatFunc K) (ι → RatFunc K)) := by
  simp only [pairConstants, rationalRead_pencilRowStack_ker, Submodule.mem_inf,
    mem_rationalPencilKernel, LinearMap.mem_ker, pairCols_rationalRead, rationalRead_zero,
    LinearMap.zero_apply, add_zero, zero_add, neg_rationalRead, ← sub_eq_add_neg, sub_eq_zero]

private def pairLeft (F ι : Type*) [Field F] : (ι → F) →ₗ[F] (ι ⊕ ι → F) where
  toFun v := Sum.elim v 0
  map_add' v w := by
    funext i
    cases i
    · rfl
    · exact (zero_add (0:F)).symm
  map_smul' a v := by
    funext i
    cases i
    · rfl
    · exact (mul_zero a).symm

private theorem pairLeft_injective (F ι : Type*) [Field F] : Function.Injective (pairLeft F ι) := by
  intro u v eq
  funext i
  exact congrFun eq (Sum.inl i)

/-- A leading no-predecessor intersection in the error quotient gives
the same no-predecessor intersection for the rational primitive
pencil at any offset. No new character restrictions are needed. -/
theorem rationalPencil_disjoint_predecessor [Fintype κ]
    (Q T D : Matrix κ ι K) (a : K)
    (visible : Disjoint D.mulVecLin.ker Q.mulVecLin.ker)
    (leading_no_pred : Disjoint (D.mulVecLin.ker.map T.mulVecLin)
      ((D.mulVecLin.ker ⊓ T.mulVecLin.ker : Submodule K (ι → K)).map Q.mulVecLin)) :
    Disjoint ((rationalPencilKernel T D a).map (rationalRead T))
      (((rationalRead D).ker ⊓ (rationalRead T).ker :
        Submodule (RatFunc K) (ι → RatFunc K)).map (rationalRead Q)) := by
  let H := D.mulVecLin.ker ⊓ T.mulVecLin.ker
  let H' := (rationalRead D).ker ⊓ (rationalRead T).ker
  let L := (pairCols D 0).mulVecLin.ker ⊓ (pairConstants Q T D).mulVecLin.ker
  let S := rationalPencilKernel (pairCols T 0) (pairCols D 0) a ⊓
    (rationalRead (pairConstants Q T D)).ker
  have leadeq : L = H.map (pairLeft K ι) := by
    apply Submodule.ext
    intro w
    change w ∈ (pairCols D 0).mulVecLin.ker ⊓ (pairConstants Q T D).mulVecLin.ker ↔ _
    rw [leading_pair_iff]
    constructor
    · rintro ⟨du,eq,hv⟩
      have tz := Submodule.disjoint_def.mp leading_no_pred (T.mulVecLin (w ∘ Sum.inl))
        ⟨_,du,rfl⟩ ⟨_,hv,eq.symm⟩
      have vz := Submodule.disjoint_def.mp visible (w ∘ Sum.inr) hv.1
        (LinearMap.mem_ker.mpr (eq.symm.trans tz))
      refine ⟨w ∘ Sum.inl,⟨du,LinearMap.mem_ker.mpr tz⟩,?_⟩
      funext i
      rcases i with i | i
      · rfl
      · exact (congrFun vz i).symm
    · rintro ⟨v,hv,rfl⟩
      change v ∈ D.mulVecLin.ker ∧ T.mulVecLin v = Q.mulVecLin 0 ∧ (0 : ι → K) ∈ H
      exact ⟨hv.1,(LinearMap.mem_ker.mp hv.2).trans (map_zero _).symm,H.zero_mem⟩
  have keep : H'.map (pairLeft (RatFunc K) ι) ≤ S := by
    rintro _ ⟨v,hv,rfl⟩
    apply (rational_pair_iff Q T D a _).mpr
    change v ∈ rationalPencilKernel T D a ∧ rationalRead T v = rationalRead Q 0 ∧
      (0 : ι → RatFunc K) ∈ H'
    have tz := LinearMap.mem_ker.mp hv.2
    have dz := LinearMap.mem_ker.mp hv.1
    refine ⟨(mem_rationalPencilKernel T D a v).mpr ?_,tz.trans (map_zero _).symm,H'.zero_mem⟩
    rw [tz,dz,smul_zero]
  have dim := rationalPencil_jointKernel_finrank_le (pairConstants Q T D) (pairCols T 0) (pairCols D 0) a
  change finrank (RatFunc K) S ≤ finrank K L at dim
  rw [leadeq,← (Submodule.equivMapOfInjective _ (pairLeft_injective K ι) H).finrank_eq] at dim
  have size : finrank (RatFunc K) (H'.map (pairLeft (RatFunc K) ι)) = finrank K H :=
    (Submodule.equivMapOfInjective _ (pairLeft_injective (RatFunc K) ι) H').finrank_eq.symm.trans
      (rationalRead_jointKernel_finrank_eq D T)
  have exactS : H'.map (pairLeft (RatFunc K) ι) = S :=
    Submodule.eq_of_le_of_finrank_le keep (by rw [size]; exact dim)
  apply Submodule.disjoint_def.mpr
  rintro y ⟨u,hu,readT⟩ ⟨v,hv,readQ⟩
  have openPair : Sum.elim u v ∈ S :=
    (rational_pair_iff Q T D a _).mpr ⟨hu,readT.trans readQ.symm,hv⟩
  rw [← exactS] at openPair
  obtain ⟨w,_,eq⟩ := openPair
  have vz : v = 0 := funext fun i => (congrFun eq (Sum.inr i)).symm
  rw [← readQ,vz,map_zero]

end RKResearch.Certified.Graded.Chronological
