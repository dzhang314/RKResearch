module

public import RKCert.ReviewedNative.StageCovariance
public import Mathlib.Algebra.Ring.Defs
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.StageCovariance

open FiniteRootedTree
open scoped FiniteRootedTree Matrix

/-- A root is a leaf, a unary advance, or a product of two proper rooted
factors. The last case counts both factors' root vertices. -/
private theorem readout_root_cases (t : FiniteRootedTree) :
    t = leaf ∨
      (∃ u, t = leaf ◂ u ∧ (t.order : ℕ) = (u.order : ℕ) + 1) ∨
      (∃ u v, t = u # v ∧ 2 ≤ (u.order : ℕ) ∧ 2 ≤ (v.order : ℕ) ∧
        (u.order : ℕ) + (v.order : ℕ) = (t.order : ℕ) + 1) := by
  cases t with
  | leaf => exact Or.inl rfl
  | butcherProduct u v =>
    cases u with
    | leaf =>
      refine Or.inr (Or.inl ⟨v, rfl, ?_⟩)
      simpa only [FiniteRootedTree.order, PNat.add_coe, PNat.one_coe] using
        Nat.add_comm 1 (v.order : ℕ)
    | butcherProduct a c =>
      refine Or.inr (Or.inr ⟨a ◂ c, leaf ◂ v, rfl, ?_, ?_, ?_⟩)
      · have ha := a.order.pos
        have hc := c.order.pos
        simp only [FiniteRootedTree.order, PNat.add_coe]
        omega
      · have hv := v.order.pos
        simp only [FiniteRootedTree.order, PNat.add_coe, PNat.one_coe]
        omega
      · simp only [FiniteRootedTree.order, PNat.add_coe, PNat.one_coe]
        omega

private theorem readout_phi_two {I R : Type*} [Fintype I] [CommSemiring R]
    (A : Matrix I I R) (t : FiniteRootedTree) (ht : (t.order : ℕ) = 2) :
    Φ t A = A *ᵥ (1 : I → R) := by
  rcases readout_root_cases t with e | ⟨v, e, hsize⟩ | ⟨u, v, _, hu, hv, hsize⟩
  · subst t
    have hbad : (1 : ℕ) = 2 := ht
    omega
  · have ev : v = leaf := by
      rcases readout_root_cases v with e | ⟨r, _, h⟩ | ⟨u, r, _, hu, hr, h⟩
      · exact e
      · have hr := r.order.pos
        omega
      · omega
    simp only [e, ev, Φ, one_mul]
  · omega

variable {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]
variable {A : Matrix I I R} {B : Matrix J J R} {S : Matrix J I R}

/-- Three scalar observations refund the first two possible defect grades.
The fresh read is paid only for high-high tree pairs in the window. The
other two reads are paid only for the first high-high pairs. In particular,
at `d = 1` the fresh and clock-propagated terms can occur in the same tree;
we annihilate both terms and do not assert an equality of defect spaces. -/
theorem elementaryWeight_eq_two_grade_readout
    {d : ℕ} (hd : 1 ≤ d) (one : S *ᵥ (1 : I → R) = 1) (intertwine : B * S = S * A)
    (flat : ∀ u : FiniteRootedTree, (u.order : ℕ) ≤ d →
      ∀ i, SupportConstant S i (Φ u A))
    (w : J → R) (b : I → R) (pair : w ᵥ* S = b)
    (fresh : ∀ u v : FiniteRootedTree,
      d < (u.order : ℕ) → d < (v.order : ℕ) →
      (u.order : ℕ) + (v.order : ℕ) ≤ 2 * d + 3 →
      w ⬝ᵥ gamma S (Φ u A) (Φ v A) = 0)
    (propagate : ∀ u v : FiniteRootedTree,
      (u.order : ℕ) = d + 1 → (v.order : ℕ) = d + 1 →
      w ⬝ᵥ (B *ᵥ gamma S (Φ u A) (Φ v A)) = 0 ∧
      w ⬝ᵥ ((B *ᵥ (1 : J → R)) * gamma S (Φ u A) (Φ v A)) = 0)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2 * d + 2) :
    w ⬝ᵥ Φ t B = b ⬝ᵥ Φ t A := by
  have stage_eq (u : FiniteRootedTree) (hu : (u.order : ℕ) ≤ 2 * d) :
      Φ u B = S *ᵥ Φ u A :=
    phi_exact_of_supportConstant one intertwine flat u hu
  have dzero (u : FiniteRootedTree) (hu : (u.order : ℕ) ≤ 2 * d) :
      delta A B S u = 0 := by
    rw [delta, stage_eq u hu, sub_self]
  have gzero_left (u v : FiniteRootedTree) (hu : (u.order : ℕ) ≤ d) :
      gamma S (Φ u A) (Φ v A) = 0 := by
    funext i
    have h := row_mulVec_mul_of_supportConstant one i (flat u hu i) (Φ v A)
    simp only [gamma, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, h, sub_self]
  have gzero_right (u v : FiniteRootedTree) (hv : (v.order : ℕ) ≤ d) :
      gamma S (Φ u A) (Φ v A) = 0 := by
    rw [gamma_comm S (Φ u A) (Φ v A), gzero_left v u hv]
  have first_cases (r : FiniteRootedTree) (hr : (r.order : ℕ) ≤ 2 * d + 1) :
      delta A B S r = 0 ∨
        ∃ u v : FiniteRootedTree, (u.order : ℕ) = d + 1 ∧ (v.order : ℕ) = d + 1 ∧
          delta A B S r = gamma S (Φ u A) (Φ v A) := by
    rcases readout_root_cases r with e | ⟨u, e, hsize⟩ | ⟨u, v, e, hu, hv, hsize⟩
    · left
      rw [e, delta_leaf one]
    · left
      rw [e, delta_unary intertwine, dzero u (by omega), Matrix.mulVec_zero]
    · have hh : delta A B S r = gamma S (Φ u A) (Φ v A) := by
        rw [e, delta_rootedSum, dzero u (by omega), dzero v (by omega)]
        simp only [zero_mul, mul_zero, add_zero]
      by_cases su : (u.order : ℕ) ≤ d
      · exact Or.inl (hh.trans (gzero_left u v su))
      · by_cases sv : (v.order : ℕ) ≤ d
        · exact Or.inl (hh.trans (gzero_right u v sv))
        · exact Or.inr ⟨u, v, by omega, by omega, hh⟩
  let c : J → R := B *ᵥ (1 : J → R)
  have first_reads (r : FiniteRootedTree) (hr : (r.order : ℕ) ≤ 2 * d + 1) :
      w ⬝ᵥ (B *ᵥ delta A B S r) = 0 ∧ w ⬝ᵥ (c * delta A B S r) = 0 := by
    rcases first_cases r hr with e | ⟨u, v, hu, hv, e⟩
    · constructor
      · rw [e, Matrix.mulVec_zero, dotProduct_zero]
      · rw [e, mul_zero, dotProduct_zero]
    · rw [e]
      exact propagate u v hu hv
  have clock_read (u v : FiniteRootedTree) (hu : 2 ≤ (u.order : ℕ))
      (hv : (v.order : ℕ) ≤ 2 * d + 1)
      (total : (u.order : ℕ) + (v.order : ℕ) ≤ 2 * d + 3) :
      w ⬝ᵥ ((S *ᵥ Φ u A) * delta A B S v) = 0 := by
    by_cases paid : (v.order : ℕ) ≤ 2 * d
    · rw [dzero v paid, mul_zero, dotProduct_zero]
    · have hu2 : (u.order : ℕ) = 2 := by omega
      have hc : S *ᵥ Φ u A = c :=
        (stage_eq u (by omega)).symm.trans (readout_phi_two B u hu2)
      rw [hc]
      exact (first_reads v hv).2
  have observed : w ⬝ᵥ delta A B S t = 0 := by
    rcases readout_root_cases t with e | ⟨u, e, hsize⟩ | ⟨u, v, e, hu, hv, hsize⟩
    · rw [e, delta_leaf one, dotProduct_zero]
    · rw [e, delta_unary intertwine]
      exact (first_reads u (by omega)).1
    · have huf : (u.order : ℕ) ≤ 2 * d + 1 := by omega
      have hvf : (v.order : ℕ) ≤ 2 * d + 1 := by omega
      have hG : w ⬝ᵥ gamma S (Φ u A) (Φ v A) = 0 := by
        by_cases su : (u.order : ℕ) ≤ d
        · rw [gzero_left u v su, dotProduct_zero]
        · by_cases sv : (v.order : ℕ) ≤ d
          · rw [gzero_right u v sv, dotProduct_zero]
          · exact fresh u v (by omega) (by omega) (by omega)
      have hleft : w ⬝ᵥ (delta A B S u * (S *ᵥ Φ v A)) = 0 := by
        rw [mul_comm (delta A B S u) (S *ᵥ Φ v A)]
        exact clock_read v u hv huf (by omega)
      have hright := clock_read u v hu hvf (by omega)
      have hcross : delta A B S u * delta A B S v = 0 := by
        by_cases paid : (u.order : ℕ) ≤ 2 * d
        · rw [dzero u paid, zero_mul]
        · rw [dzero v (by omega), mul_zero]
      simp only [e, delta_rootedSum, hcross, add_zero, dotProduct_add, hG, hleft, hright]
  apply sub_eq_zero.mp
  simpa only [delta, dotProduct_sub, Matrix.dotProduct_mulVec, pair] using observed

end RKResearch.Certified.StageCovariance
