module

public import RKCert.ReviewedNative.NearOrderClockReanchor
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Refunded one-row affine transport, with exact rooted grade windows. -/
namespace RKResearch.Certified.LaggedZeroScoreShear

open FiniteRootedTree
open scoped Matrix FiniteRootedTree

section Ring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The numerical row edit and actual unary intertwining. Over a field
the standard lower triangular edit provides all four equations. -/
structure Edit (A A' S : Matrix ι ι R) (i j : ι) (a : R) : Prop where
  mapOne : S *ᵥ (1 : ι → R) = 1
  fixed : ∀ (v : ι → R) (z : ι), z ≠ j → (S *ᵥ v) z = v z
  mix : ∀ v : ι → R, (S *ᵥ v) j = v i + a * (v j - v i)
  advance : ∀ v : ι → R, A' *ᵥ (S *ᵥ v) = S *ᵥ (A *ᵥ v)

variable {A A' S : Matrix ι ι R} {i j : ι} {a : R} {k : ℕ}

/-- A one-row numerical difference is an exact supported axis. -/
private theorem eq_add_single_of_agree {v w : ι → R} {j : ι}
    (h : ∀ z, z ≠ j → v z = w z) :
    v = w + Pi.single j (v j - w j) := by
  funext z
  by_cases hz : z = j
  · subst z
    simp only [Pi.add_apply, Pi.single_eq_same]
    ring
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hz, add_zero, h z hz]

private theorem mul_of_equal_left (D : Edit A A' S i j a)
    {u v : ι → R} (h : u i = u j) :
    S *ᵥ (u * v) = (S *ᵥ u) * (S *ᵥ v) := by
  funext z
  by_cases hz : z = j
  · subst z
    simp only [Pi.mul_apply, D.mix, h, sub_self, mul_zero, add_zero]
    ring
  · simp only [Pi.mul_apply, D.fixed _ _ hz]

private theorem eq_leaf_of_order_le_one (t : FiniteRootedTree)
    (ht : (t.order : ℕ) ≤ 1) : t = leaf := by
  cases t with
  | leaf => rfl
  | butcherProduct u v =>
    have hu := u.order.pos
    have hv := v.order.pos
    simp only [FiniteRootedTree.order, PNat.add_coe] at ht
    omega

/-- Shared grade k pays exact Butcher vector transport through grade 2k+1. -/
theorem phi_exact (D : Edit A A' S i j a)
    (shared : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ k + 1 → Φ t A i = Φ t A j)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2 * k + 2) :
    Φ t A' = S *ᵥ Φ t A := by
  induction t with
  | leaf =>
    simpa only [Φ] using D.mapOne.symm
  | butcherProduct u v ihu ihv =>
    have huPos := u.order.pos
    have hvPos := v.order.pos
    simp only [FiniteRootedTree.order, PNat.add_coe] at ht
    have hu : (u.order : ℕ) ≤ 2 * k + 2 := by omega
    have hv : (v.order : ℕ) ≤ 2 * k + 2 := by omega
    simp only [Φ, ihu hu, ihv hv, D.advance]
    symm
    by_cases huSmall : (u.order : ℕ) ≤ k + 1
    · exact mul_of_equal_left D (shared u huSmall)
    · have hvSmall : ((leaf ◂ v).order : ℕ) ≤ k + 1 := by
        simp only [FiniteRootedTree.order, PNat.add_coe, PNat.one_coe]
        omega
      have hvEq : (A *ᵥ Φ v A) i = (A *ᵥ Φ v A) j := by
        simpa only [Φ, one_mul] using shared (leaf ◂ v) hvSmall
      simpa only [mul_comm] using
        (mul_of_equal_left D (u := A *ᵥ Φ v A) (v := Φ u A) hvEq)

/-- At grade 2k+2 the first possible error is only at the edited row. -/
theorem phi_one_axis (D : Edit A A' S i j a)
    (shared : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ k + 1 → Φ t A i = Φ t A j)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2 * k + 3) :
    ∃ x : R, Φ t A' = (S *ᵥ Φ t A) + Pi.single j x := by
  have hOff : ∀ z, z ≠ j → Φ t A' z = (S *ᵥ Φ t A) z := by
    intro z hz
    cases t with
    | leaf =>
      simp only [Φ, D.mapOne]
    | butcherProduct u v =>
      have huPos := u.order.pos
      have hvPos := v.order.pos
      simp only [FiniteRootedTree.order, PNat.add_coe] at ht
      have hu : (u.order : ℕ) ≤ 2 * k + 2 := by omega
      have hv : (v.order : ℕ) ≤ 2 * k + 2 := by omega
      simp only [Φ, phi_exact D shared u hu, phi_exact D shared v hv,
        D.advance, D.fixed _ _ hz, Pi.mul_apply]
  exact ⟨_, eq_add_single_of_agree hOff⟩

/-- The extra grade can see at most one unary advance of that same axis. -/
theorem phi_one_advance (D : Edit A A' S i j a)
    (shared : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ k + 1 → Φ t A i = Φ t A j)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2 * k + 4) :
    ∃ x y : R, Φ t A' =
      (S *ᵥ Φ t A) + Pi.single j x + (A' *ᵥ Pi.single j y) := by
  cases t with
  | leaf =>
    exact ⟨0, 0, by simp only [Φ, D.mapOne, Pi.single_zero, Matrix.mulVec_zero, add_zero]⟩
  | butcherProduct u v =>
    have huPos := u.order.pos
    have hvPos := v.order.pos
    simp only [FiniteRootedTree.order, PNat.add_coe] at ht
    by_cases hvSmall : (v.order : ℕ) ≤ 2 * k + 2
    · have hu : (u.order : ℕ) ≤ 2 * k + 3 := by omega
      obtain ⟨x, hU⟩ := phi_one_axis D shared u hu
      have hUOff (z : ι) (hz : z ≠ j) : Φ u A' z = (S *ᵥ Φ u A) z := by
        rw [hU, Pi.add_apply, Pi.single_eq_of_ne hz, add_zero]
      have hOff (z : ι) (hz : z ≠ j) :
          Φ (u ◂ v) A' z = (S *ᵥ Φ (u ◂ v) A) z := by
        simp only [Φ, phi_exact D shared v hvSmall, D.advance,
          Pi.mul_apply, hUOff z hz, D.fixed _ _ hz]
      refine ⟨Φ (u ◂ v) A' j - (S *ᵥ Φ (u ◂ v) A) j, 0, ?_⟩
      simpa only [Pi.single_zero, Matrix.mulVec_zero, add_zero] using
        eq_add_single_of_agree hOff
    · have huLeaf : u = leaf := eq_leaf_of_order_le_one u (by omega)
      subst u
      have hv : (v.order : ℕ) ≤ 2 * k + 3 := by omega
      obtain ⟨y, hV⟩ := phi_one_axis D shared v hv
      exact ⟨0, y, by
        simp only [Φ, one_mul, hV, Matrix.mulVec_add, D.advance, Pi.single_zero, add_zero]⟩

/-- The two exact original weighted vanishing tests refund both errors. -/
theorem elementaryWeight (D : Edit A A' S i j a)
    (shared : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ k + 1 → Φ t A i = Φ t A j)
    {b b' : ι → R} (pair : ∀ v : ι → R, b' ⬝ᵥ (S *ᵥ v) = b ⬝ᵥ v)
    (zero : b' j = 0) (zeroAdvance : (b' ᵥ* A') j = 0)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2 * k + 4) :
    b' ⬝ᵥ Φ t A' = b ⬝ᵥ Φ t A := by
  obtain ⟨x, y, h⟩ := phi_one_advance D shared t ht
  have hAxis : b' ⬝ᵥ Pi.single j x = 0 := by
    rw [dotProduct_single, zero, zero_mul]
  have hAdvance : b' ⬝ᵥ (A' *ᵥ Pi.single j y) = 0 := by
    rw [Matrix.dotProduct_mulVec, dotProduct_single, zeroAdvance, zero_mul]
  rw [h, dotProduct_add, dotProduct_add, pair, hAxis, hAdvance, add_zero, add_zero]

theorem hasOrder_iff (D : Edit A A' S i j a)
    (shared : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ k + 1 → Φ t A i = Φ t A j)
    {b b' : ι → R} (pair : ∀ v : ι → R, b' ⬝ᵥ (S *ᵥ v) = b ⬝ᵥ v)
    (zero : b' j = 0) (zeroAdvance : (b' ᵥ* A') j = 0)
    {p : ℕ} (hp : p ≤ 2 * k + 4) :
    HasOrder p A' b' ↔ HasOrder p A b := by
  constructor
  · intro h t ht
    simpa only [elementaryWeight D shared pair zero zeroAdvance t (ht.trans hp)] using h t ht
  · intro h t ht
    simpa only [elementaryWeight D shared pair zero zeroAdvance t (ht.trans hp)] using h t ht

end Ring

section Field

open NearOrderClockReanchor

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [Field R]
variable {i j : ι} {a : R}

theorem rowEdit_edit (A : Matrix ι ι R) (hij : i ≠ j) (ha : a ≠ 0) :
    Edit A (editedMatrix i i j a A) (rowEdit i i j a) i j a where
  mapOne := rowEdit_mulVec_one i i j a
  fixed := fun v _ hz => rowEdit_mulVec_of_ne i i j a v hz
  mix := rowEdit_mulVec_self i i j a
  advance := editedMatrix_intertwine A hij hij ha

theorem edited_hasOrder_iff (A : Matrix ι ι R) (b : ι → R)
    (hij : i ≠ j) (ha : a ≠ 0)
    (hb : b j = 0) (hbA : (b ᵥ* A) j = 0)
    {k p : ℕ} (hp : p ≤ 2 * k + 4)
    (shared : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ k + 1 → Φ t A i = Φ t A j) :
    HasOrder p (editedMatrix i i j a A) (editedWeights i i j a b) ↔ HasOrder p A b := by
  have hB : editedWeights i i j a b = b :=
    vecMul_rowEdit_of_zero i i j a⁻¹ hb
  have transported :
      editedWeights i i j a b ᵥ* editedMatrix i i j a A =
        (b ᵥ* A) ᵥ* rowEdit i i j a⁻¹ := by
    simp only [editedWeights, editedMatrix, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc, rowEdit_inv_mul hij hij ha, Matrix.one_mul]
  have hBA : (editedWeights i i j a b ᵥ* editedMatrix i i j a A) j = 0 := by
    rw [transported, vecMul_rowEdit_of_zero i i j a⁻¹ hbA, hbA]
  exact hasOrder_iff (rowEdit_edit A hij ha) shared
    (editedWeights_pairing b hij hij ha) (by rw [hB, hb]) hBA hp

end Field

end RKResearch.Certified.LaggedZeroScoreShear
