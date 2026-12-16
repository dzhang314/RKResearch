module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestriction
import Lean.Elab.Tactic.Omega

public section

/-! # Literal head and interval coordinates for a physical prefix -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {n b c : ℕ}

/-- The physical stages between two cuts. -/
abbrev PhysicalInterval (n b c : ℕ) := {i : Fin n // b ≤ i.val ∧ i.val < c}

/-- A positive-start physical interval has literal terminal coordinates. -/
@[expose] def physicalIntervalInclusion (b0 : 0 < b) :
    PhysicalInterval n b c ↪ PhysicalPrefix n c :=
  ⟨fun i => ⟨i.val,b0.trans_le i.property.1,i.property.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun i : PhysicalPrefix n c => i.val) h)⟩

/-- A terminal prefix is exactly its earlier physical head plus its
intervening interval, with no virtual-origin coordinate. -/
@[expose] def physicalPrefixSplit (bc : b ≤ c) (b0 : 0 < b) :
    PhysicalPrefix n b ⊕ PhysicalInterval n b c ≃ PhysicalPrefix n c where
  toFun := Sum.elim (physicalPrefixInclusion bc) (physicalIntervalInclusion b0)
  invFun i := if h : i.val.val < b then .inl ⟨i.val,i.property.1,h⟩
    else .inr ⟨i.val,Nat.le_of_not_gt h,i.property.2⟩
  left_inv := by
    rintro (i | i)
    · change (if h : i.val.val < b then Sum.inl ⟨i.val,i.property.1,h⟩
        else Sum.inr ⟨i.val,Nat.le_of_not_gt h,i.property.2.trans_le bc⟩) = (Sum.inl i : PhysicalPrefix n b ⊕ PhysicalInterval n b c)
      split
      · rfl
      · rename_i h
        exact False.elim (h i.property.2)
    · change (if h : i.val.val < b then Sum.inl ⟨i.val,b0.trans_le i.property.1,h⟩
        else Sum.inr ⟨i.val,Nat.le_of_not_gt h,i.property.2⟩) = (Sum.inr i : PhysicalPrefix n b ⊕ PhysicalInterval n b c)
      split
      · rename_i h
        exact False.elim (Nat.not_lt.mpr i.property.1 h)
      · rfl
  right_inv i := by
    change Sum.elim (physicalPrefixInclusion bc) (physicalIntervalInclusion b0)
      (if h : i.val.val < b then Sum.inl ⟨i.val,i.property.1,h⟩
        else Sum.inr ⟨i.val,Nat.le_of_not_gt h,i.property.2⟩) = i
    split <;> rfl

@[simp] theorem physicalPrefixSplit_inl (bc : b ≤ c) (b0 : 0 < b)
    (i : PhysicalPrefix n b) :
    physicalPrefixSplit bc b0 (.inl i) = physicalPrefixInclusion bc i := rfl

@[simp] theorem physicalPrefixSplit_inr (bc : b ≤ c) (b0 : 0 < b)
    (i : PhysicalInterval n b c) :
    physicalPrefixSplit bc b0 (.inr i) = physicalIntervalInclusion b0 i := rfl

/-- A matrix read on all physical columns splits into the literal
head and interval reads. -/
theorem physicalPrefix_mulVec_split {R η : Type*} [NonUnitalNonAssocSemiring R]
    (bc : b ≤ c) (b0 : 0 < b) (M : Matrix η (PhysicalPrefix n c) R)
    (v : PhysicalPrefix n c → R) :
    M *ᵥ v = (M.submatrix id (physicalPrefixInclusion bc)) *ᵥ (v ∘ physicalPrefixInclusion bc) +
      (M.submatrix id (physicalIntervalInclusion b0)) *ᵥ (v ∘ physicalIntervalInclusion b0) := by
  classical
  funext i
  change (∑ j, M i j * v j) = (∑ j, M i (physicalPrefixInclusion bc j) * v (physicalPrefixInclusion bc j)) +
    ∑ j, M i (physicalIntervalInclusion b0 j) * v (physicalIntervalInclusion b0 j)
  let e := physicalPrefixSplit (n := n) bc b0
  rw [← Fintype.sum_equiv e (fun j => M i (e j) * v (e j)) (fun j => M i j * v j)
    (fun _ => rfl), Fintype.sum_sum_type]
  rfl

/-- When a matrix does not read across the cut in its head rows,
the head of its product is the head submatrix applied to the head. -/
theorem physicalPrefix_mulVec_head {R : Type*} [NonUnitalNonAssocSemiring R]
    (bc : b ≤ c) (b0 : 0 < b) (M : Matrix (PhysicalPrefix n c) (PhysicalPrefix n c) R)
    (lower : ∀ i j, i.val.val < j.val.val → M i j = 0)
    (v : PhysicalPrefix n c → R) :
    (M *ᵥ v) ∘ physicalPrefixInclusion bc =
      (M.submatrix (physicalPrefixInclusion bc) (physicalPrefixInclusion bc)) *ᵥ
        (v ∘ physicalPrefixInclusion bc) := by
  classical
  rw [physicalPrefix_mulVec_split bc b0]
  funext i
  change (_ : R) + (∑ j : PhysicalInterval n b c,
    M (physicalPrefixInclusion bc i) (physicalIntervalInclusion b0 j) *
      v (physicalIntervalInclusion b0 j)) = _
  rw [Finset.sum_eq_zero (fun j _ => by
    rw [lower _ _ (i.property.2.trans_le j.property.1),zero_mul]),add_zero]
  rfl

end RKResearch.Certified.Graded.Chronological
