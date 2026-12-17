module

public import RKCert.ReviewedNative.RootedCausalRefund
public import Mathlib.Data.ZMod.Basic

import RKCert.ReviewedNative.FiniteOrderCheck
import Mathlib.LinearAlgebra.Matrix.Notation

public section

open RKResearch RKResearch.Certified RKResearch.Certified.Graded
open RKResearch.FiniteRootedTree
open scoped FiniteRootedTree Matrix

namespace RootedRefundModTwentyFive

def A : Matrix (Fin 4) (Fin 4) (ZMod 25) :=
  !![0, 0, 0, 0; 13, 0, 0, 0; 0, 13, 0, 0; 0, 0, 1, 0]

def b : Fin 4 → ZMod 25 := ![21, 17, 17, 21]
def v : Fin 4 → ZMod 25 := ![0, 3, 22, 0]
def r : Fin 4 → ZMod 25 := ![0, 21, 4, 0]

def refunded : Matrix (Fin 4) (Fin 4) (ZMod 25) :=
  RootedRefund.edited A (mat A v - (0 : ZMod 25) • v) r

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

/-- The same physical RK4 refund works over a genuinely nonreduced ring,
changes the paid tall profile, and keeps the clocks and ordinary order. -/
theorem nonreduced_refund :
    (5 : ZMod 25) ≠ 0 ∧ (5 : ZMod 25) ^ 2 = 0 ∧
    HasOrder 4 refunded b ∧ nodes refunded = nodes A ∧ mat refunded v = 0 ∧
    refunded.IsLowerTriangular ∧ refunded 2 2 = 19 ∧ A 2 2 = 0 ∧
    Φ (.leaf ◂ (.leaf ◂ (.leaf ◂ .leaf))) refunded 2 = 11 ∧
    Φ (.leaf ◂ (.leaf ◂ (.leaf ◂ .leaf))) A 2 = 0 := by
  have ord : HasOrder 4 A b := (checkOrder_iff A b 4).mp (by decide +kernel)
  let t : FiniteRootedTree := .leaf ◂ (.leaf ◂ .leaf)
  let u : FiniteRootedTree := (.leaf ◂ .leaf) ◂ .leaf
  have vE : v ∈ treeSpace A 2 := by
    have eq : v = Φ t A - (13 : ZMod 25) • Φ u A := by
      funext i
      exact (by decide +kernel : ∀ k : Fin 4, v k = (Φ t A - (13 : ZMod 25) • Φ u A) k) i
    rw [eq]
    exact (treeSpace A 2).sub_mem (Φ_mem_treeSpace A t (by decide))
      ((treeSpace A 2).smul_mem _ (Φ_mem_treeSpace A u (by decide)))
  have clock : diag (nodes A) v = (13 : ZMod 25) • v := by
    funext i
    exact (by decide +kernel : ∀ k : Fin 4,
      diag (nodes A) v k = ((13 : ZMod 25) • v) k) i
  have quiet : row b v = 0 := by decide +kernel
  have select : row r v = 1 := by decide +kernel
  obtain ⟨ord', clk, eig⟩ :=
    RootedRefund.refund_preserves_order_and_clocks (a := (0 : ZMod 25)) (j := 2)
      ord vE clock quiet selector_quiet select
  refine ⟨by decide +kernel, by decide +kernel, ord', clk, ?_, ?_⟩
  · simpa only [refunded, zero_smul] using eig
  · decide +kernel

end RootedRefundModTwentyFive

#print axioms RootedRefundModTwentyFive.nonreduced_refund
