module

public import RKCert.ReviewedNative.RootedCausalRefund
public import Mathlib.Algebra.Field.ZMod
import RKCert.ReviewedNative.FiniteOrderCheck
import Mathlib.LinearAlgebra.Matrix.Notation

public section

open RKResearch RKResearch.Certified RKResearch.Certified.Graded
open RKResearch.FiniteRootedTree
open scoped FiniteRootedTree Matrix

namespace RootedRefundModFive

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The classical explicit RK4 tableau, interpreted over the field of five elements. -/
def A : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![0, 0, 0, 0; 3, 0, 0, 0; 0, 3, 0, 0; 0, 0, 1, 0]

def b : Fin 4 → ZMod 5 := ![1, 2, 2, 1]
def v : Fin 4 → ZMod 5 := ![0, 3, 2, 0]
def r : Fin 4 → ZMod 5 := ![0, 1, 4, 0]

private theorem orderFour : HasOrder 4 A b := by
  apply (checkOrder_iff A b 4).mp
  decide +kernel

private theorem v_grade : v ∈ treeSpace A 2 := by
  let t : FiniteRootedTree := .leaf ◂ (.leaf ◂ .leaf)
  let u : FiniteRootedTree := (.leaf ◂ .leaf) ◂ .leaf
  have hv : v = Φ t A - (3 : ZMod 5) • Φ u A := by
    funext i
    exact (by decide +kernel : ∀ k : Fin 4, v k = (Φ t A - (3 : ZMod 5) • Φ u A) k) i
  rw [hv]
  exact (treeSpace A 2).sub_mem (Φ_mem_treeSpace A t (by decide))
    ((treeSpace A 2).smul_mem _ (Φ_mem_treeSpace A u (by decide)))

private theorem leaf_of_order_one (t : FiniteRootedTree) (h : (t.order : ℕ) = 1) :
    t = .leaf := by
  cases t with
  | leaf => rfl
  | butcherProduct t u =>
      have ht := t.order.pos
      have hu := u.order.pos
      simp only [order, PNat.add_coe] at h
      omega

private theorem selector_quiet : treeSpace A (2 - 1) ≤ (row r).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, rfl⟩
  change row r (Φ t A) = 0
  cases t with
  | leaf => decide +kernel
  | butcherProduct t u =>
      have ht0 := t.order.pos
      have hu0 := u.order.pos
      simp only [order, PNat.add_coe] at ht
      rw [leaf_of_order_one t (by omega), leaf_of_order_one u (by omega)]
      decide +kernel

def refunded : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  RootedRefund.edited A (mat A v - (0 : ZMod 5) • v) r

/-- A nontrivial characteristic-five refund: the extended DIRK tableau
still has ordinary order at least four, with exactly the original clocks. -/
theorem refunded_properties :
    HasOrder 4 refunded b ∧ nodes refunded = nodes A ∧ mat refunded v = 0 := by
  have clock : diag (nodes A) v = (3 : ZMod 5) • v := by
    funext i
    exact (by decide +kernel : ∀ k : Fin 4,
      diag (nodes A) v k = ((3 : ZMod 5) • v) k) i
  have quiet : row b v = 0 := by decide +kernel
  have select : row r v = 1 := by decide +kernel
  obtain ⟨ord, nodesEq, eigen⟩ :=
    RootedRefund.refund_preserves_order_and_clocks (a := (0 : ZMod 5)) (j := 2)
      orderFour v_grade clock quiet selector_quiet select
  refine ⟨ord, nodesEq, ?_⟩
  simpa only [refunded, zero_smul] using eigen

theorem actual_nonzero_edit : refunded 2 2 = 4 ∧ A 2 2 = 0 := by decide +kernel

theorem refunded_lower : refunded.IsLowerTriangular := by
  apply RootedRefund.edited_lowerTriangular
  · decide +kernel
  · decide +kernel

/-- The proof preserves order, not the actual grade-three tall column. -/
theorem tall_column_changes :
    Φ (.leaf ◂ (.leaf ◂ (.leaf ◂ .leaf))) refunded 2 = 1 ∧
      Φ (.leaf ◂ (.leaf ◂ (.leaf ◂ .leaf))) A 2 = 0 := by decide +kernel

end RootedRefundModFive

#print axioms RKResearch.Certified.Graded.RootedRefund.edited_tree_sub_mem
#print axioms RKResearch.Certified.Graded.RootedRefund.probe_mat_eq
#print axioms RKResearch.Certified.Graded.RootedRefund.probe_mul_normTree
#print axioms RKResearch.Certified.Graded.RootedRefund.hasOrder_edited
#print axioms RKResearch.Certified.Graded.RootedRefund.refund_preserves_order_and_clocks
#print axioms RootedRefundModFive.refunded_properties
#print axioms RootedRefundModFive.actual_nonzero_edit
#print axioms RootedRefundModFive.refunded_lower
#print axioms RootedRefundModFive.tall_column_changes
