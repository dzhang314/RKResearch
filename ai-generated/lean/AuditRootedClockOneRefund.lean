module

public import RKCert.ReviewedNative.RootedCausalRefund
public import Mathlib.Data.ZMod.Basic

import RKCert.ReviewedNative.FiniteOrderCheck
import Mathlib.LinearAlgebra.Matrix.Notation

public section

open RKResearch RKResearch.Certified RKResearch.Certified.Graded
open RKResearch.FiniteRootedTree
open scoped Matrix FiniteRootedTree

namespace RootedRefundClockOneFixture

/-- RK4 followed by two identical actual c=1/2 rows, with opposite
nonzero weights. Both use the original numerical-unit stage. -/
def A : Matrix (Fin 6) (Fin 6) (ZMod 25) :=
  !![0, 0, 0, 0, 0, 0; 13, 0, 0, 0, 0, 0; 0, 13, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0; 0, 0, 0, 13, 0, 0; 0, 0, 0, 13, 0, 0]

def b : Fin 6 → ZMod 25 := ![21, 17, 17, 21, 1, 24]
def v : Fin 6 → ZMod 25 := ![0, 0, 0, 1, 0, 0]
def r : Fin 6 → ZMod 25 := ![1, 23, 0, 1, 0, 0]

def refunded : Matrix (Fin 6) (Fin 6) (ZMod 25) := RootedRefund.edited A (mat A v) r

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
      rw [(coe_order_eq_one_iff_leaf t).mp (by omega), (coe_order_eq_one_iff_leaf u).mp (by omega)]
      decide +kernel

/-- A non-output-neutral direction at clock one genuinely changes a
paid live tall-tree read, but its strict refund preserves all paid order. -/
theorem live_terminal_refund :
    row b v ≠ 0 ∧ HasOrder 4 refunded b ∧ nodes refunded = nodes A ∧ mat refunded v = 0 ∧
    b ᵥ* refunded = b ᵥ* A ∧ (∀ i k, i ≤ k → refunded i k = 0) ∧
    Φ (.leaf ◂ (.leaf ◂ (.leaf ◂ .leaf))) refunded 4 = 0 ∧
    Φ (.leaf ◂ (.leaf ◂ (.leaf ◂ .leaf))) A 4 = 19 ∧ b 4 = 1 := by
  have orderFour : HasOrder 4 A b := (checkOrder_iff A b 4).mp (by decide +kernel)
  let t : FiniteRootedTree := (.leaf ◂ .leaf) ◂ .leaf
  let u : FiniteRootedTree := .leaf ◂ .leaf
  have vE : v ∈ treeSpace A 2 := by
    have eq : v = (2 : ZMod 25) • Φ t A - Φ u A := by
      funext i
      exact (by decide +kernel : ∀ k : Fin 6, v k = ((2 : ZMod 25) • Φ t A - Φ u A) k) i
    rw [eq]
    exact (treeSpace A 2).sub_mem ((treeSpace A 2).smul_mem _ (Φ_mem_treeSpace A t (by decide)))
      (Φ_mem_treeSpace A u (by decide))
  have clock : diag (nodes A) v = v := by
    funext i
    exact (by decide +kernel : ∀ k : Fin 6, diag (nodes A) v k = v k) i
  have see : row r v = 1 := by decide +kernel
  obtain ⟨ord, clk, eig⟩ := RootedRefund.refund_at_clock_one orderFour vE clock selector_quiet see
  refine ⟨by decide +kernel, ord, clk, eig,
    RootedRefund.refund_at_clock_one_preserves_weighted_row orderFour vE clock (by decide),
    ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  apply RootedRefund.edited_strictLower
  · intro i k hik
    exact (by decide +kernel : ∀ ik : Fin 6 × Fin 6, ik.1 ≤ ik.2 → A ik.1 ik.2 = 0) (i, k) hik
  · intro i k hik
    exact (by decide +kernel : ∀ ik : Fin 6 × Fin 6, ik.1 ≤ ik.2 →
      mat A v ik.1 * r ik.2 = 0) (i, k) hik

end RootedRefundClockOneFixture

#print axioms RKResearch.Certified.Graded.RootedRefund.hasOrder_edited_of_paid_defect
#print axioms RKResearch.Certified.Graded.RootedRefund.refund_at_clock_one
#print axioms RKResearch.Certified.Graded.RootedRefund.refund_at_clock_one_preserves_weighted_row
#print axioms RootedRefundClockOneFixture.live_terminal_refund
