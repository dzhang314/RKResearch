module

public import RKCert.ReviewedNative.Chronological.AnchoredPhysicalBlock
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixErrorLift
import Mathlib.Tactic.Abel

public section

/-! # Detecting the head by the corrected full-block coupling

Subtract the lift of the head primitive error before reading the
new block. The supported terminal primitive kernel makes that
coupling injective modulo the block's own primitive image. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K] {n b c : ℕ}

/-- A head state killed by the earlier primitive and corrected
coupling lifts into the actual later primitive kernel. This also
applies when the later kernel has some live head directions. -/
theorem physicalPrefix_coupled_kernel_has_lift
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j = 0)
    (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0 < b)
    (E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K))
    (into : ∀ w, E w ∈ prefixErrors W c)
    (sectionOn : ∀ u ∈ prefixErrors W b, physicalPrefixRestriction bc (E u) = u) :
    let h := physicalPrefixInclusion (n := n) bc
    let f := physicalIntervalInclusion (n := n) (c := c) b0
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let L := A.submatrix f f
    let A₀ := A.submatrix f h
    let A₁ := A.submatrix h h
    let F := E.toMatrix'.submatrix f id
    let C := A₀-F*A₁
    L.mulVecLin.ker = LinearMap.range L.mulVecLin →
    ∀ u ∈ (prefixPrimitive M W b).ker, u ∈ (L*C).mulVecLin.ker →
      ∃ w ∈ (prefixPrimitive M W c).ker, physicalPrefixRestriction bc w = u := by
  classical
  intro h f A L A₀ A₁ F C full u ku cu
  have headError : A₁.mulVecLin u ∈ prefixErrors W b :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp ku)
  have intoImage : C.mulVecLin u ∈ LinearMap.range L.mulVecLin := by
    rw [← full]
    apply LinearMap.mem_ker.mpr
    have z := LinearMap.mem_ker.mp cu
    rwa [Matrix.mulVecLin_mul,LinearMap.comp_apply] at z
  obtain ⟨z,ez⟩ := intoImage
  let w : PhysicalPrefix n c → K := Sum.elim u (-z) ∘ (physicalPrefixSplit bc b0).symm
  have headW : w ∘ h = u := by
    funext i
    change Sum.elim u (-z) ((physicalPrefixSplit bc b0).symm (physicalPrefixSplit bc b0 (Sum.inl i))) = u i
    rw [Equiv.symm_apply_apply]
    rfl
  have lateW : w ∘ f = -z := by
    funext j
    change Sum.elim u (-z) ((physicalPrefixSplit bc b0).symm (physicalPrefixSplit bc b0 (Sum.inr j))) = (-z) j
    rw [Equiv.symm_apply_apply]
    rfl
  have joint : A.mulVecLin w = E (A₁.mulVecLin u) := by
    funext i
    obtain ⟨j,rfl⟩ := (physicalPrefixSplit bc b0).surjective i
    rcases j with j | j
    · have same : (A.mulVecLin w) ∘ h = A₁.mulVecLin u := by
        change ((A *ᵥ w) ∘ h) = A₁ *ᵥ u
        rw [← headW]
        exact physicalPrefix_mulVec_head bc b0 A (fun i j lt => lower i.val j.val lt) w
      exact (congrFun same j).trans
        ((congrFun (sectionOn (A₁.mulVecLin u) headError) j).symm)
    · have read : (A.mulVecLin w) (f j) = (A₀.mulVecLin u + L.mulVecLin (-z)) j := by
        have eq := congrFun (physicalPrefix_mulVec_split bc b0 A w) (f j)
        change (A.mulVecLin w) (f j) =
          (A₀.mulVecLin (w ∘ h) + L.mulVecLin (w ∘ f)) j at eq
        rwa [headW,lateW] at eq
      have sub : C.mulVecLin u = A₀.mulVecLin u - F.mulVecLin (A₁.mulVecLin u) := by
        change (A₀ - F*A₁) *ᵥ u = A₀ *ᵥ u - F *ᵥ (A₁ *ᵥ u)
        rw [Matrix.sub_mulVec,Matrix.mulVec_mulVec]
      have val : A₀.mulVecLin u + L.mulVecLin (-z) = F.mulVecLin (A₁.mulVecLin u) := by
        rw [map_neg,ez,sub]
        abel
      rw [physicalPrefixSplit_inr,read,val]
      exact congrFun (LinearMap.toMatrix'_mulVec E (A₁.mulVecLin u)) (f j)
  have wk : w ∈ (prefixPrimitive M W c).ker := by
    apply LinearMap.mem_ker.mpr
    change (prefixErrors W c).mkQ (A.mulVecLin w) = 0
    rw [joint]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (into _)
  exact ⟨w,wk,headW⟩

/-- If the terminal primitive kernel is entirely supported on the
new block, the corrected coupling detects the head primitive
kernel after applying the block primitive once more. -/
theorem physicalPrefix_supported_coupling_detect
    (M : Matrix (Fin n) (Fin n) K) (lower : ∀ i j, i.val < j.val → M i j = 0)
    (W : Submodule K (Fin n → K)) (bc : b ≤ c) (b0 : 0 < b)
    (E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K))
    (into : ∀ w, E w ∈ prefixErrors W c)
    (sectionOn : ∀ u ∈ prefixErrors W b, physicalPrefixRestriction bc (E u) = u)
    (support : ∀ w ∈ (prefixPrimitive M W c).ker, w ∘ physicalPrefixInclusion bc = 0) :
    let h := physicalPrefixInclusion (n := n) bc
    let f := physicalIntervalInclusion (n := n) (c := c) b0
    let A := M.submatrix (Subtype.val : PhysicalPrefix n c → Fin n) Subtype.val
    let L := A.submatrix f f
    let A₀ := A.submatrix f h
    let A₁ := A.submatrix h h
    let F := E.toMatrix'.submatrix f id
    let C := A₀-F*A₁
    L.mulVecLin.ker = LinearMap.range L.mulVecLin →
    Disjoint (prefixPrimitive M W b).ker (L*C).mulVecLin.ker := by
  intro h f A L A₀ A₁ F C full
  apply Submodule.disjoint_def.mpr
  intro u hu hc
  obtain ⟨w,hw,hr⟩ := physicalPrefix_coupled_kernel_has_lift M lower W bc b0 E into sectionOn full u hu hc
  exact hr.symm.trans (support w hw)

end RKResearch.Certified.Graded.Chronological
