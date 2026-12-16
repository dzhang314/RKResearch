module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestriction
public import RKCert.ReviewedNative.Chronological.RationalPrefixRank
import Lean.Elab.Tactic.Omega

public section

/-! # An adjacent physical prefix is a one-row deletion -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K β : Type*} [Field K] [Fintype β] {n c : ℕ}

/-- The last row of a nonempty physical prefix whose cut is c+1. -/
@[expose] def physicalPrefixLast (positive : 0 < c) (valid : c < n) :
    PhysicalPrefix n (c+1) := ⟨⟨c,valid⟩, positive, Nat.lt_succ_self c⟩

/-- Drop the last physical row while retaining full-column rank
under the clock-observation assumption of the rational rank lemma. -/
theorem physicalPrefix_delete_last_injective (positive : 0 < c) (valid : c < n)
    {κ : Type*} (T D : Matrix κ (PhysicalPrefix n (c+1)) K) (a : K)
    (U : Matrix (PhysicalPrefix n (c+1)) β (RatFunc K))
    (pencil : ∀ x, U.mulVecLin x ∈ rationalPencilKernel T D a)
    (clock : Function.Injective ((rationalRead T).comp U.mulVecLin)) :
    Function.Injective
      (U.submatrix (physicalPrefixInclusion (Nat.le_succ c)) id).mulVecLin := by
  let last := physicalPrefixLast positive valid
  have kept := rationalPencil_delete_row_injective T D a U last pencil clock
  intro x y eq
  apply kept
  funext i
  have lt : i.val.val.val < c := by
    have le := Nat.lt_succ_iff.mp i.val.property.2
    have ne : i.val.val.val ≠ c := by
      intro h
      exact i.property (Subtype.ext (Fin.ext h))
    omega
  let j : PhysicalPrefix n c := ⟨i.val.val,i.val.property.1,lt⟩
  exact congrFun eq j

end RKResearch.Certified.Graded.Chronological
