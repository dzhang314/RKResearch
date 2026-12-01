module

public import RKResearch.OrderConditions
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A strictly causal same-clock row re-anchor preserving actual rooted order. -/
namespace RKResearch.Certified.NearOrderClockReanchor

open FiniteRootedTree
open scoped Matrix FiniteRootedTree BigOperators

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [Field R]

/-- Change only row l, reading v j + a * (v l - v k). -/
def rowEdit (k j l : ι) (a : R) : Matrix ι ι R :=
  fun i => if i = l then Pi.single j 1 + a • (Pi.single l 1 - Pi.single k 1)
    else Pi.single i 1

theorem rowEdit_mulVec_self (k j l : ι) (a : R) (v : ι → R) :
    (rowEdit k j l a *ᵥ v) l = v j + a * (v l - v k) := by
  change rowEdit k j l a l ⬝ᵥ v = _
  simp only [rowEdit, eq_self, ite_true, add_dotProduct, smul_dotProduct,
    sub_dotProduct, single_dotProduct, one_mul, smul_eq_mul]

theorem rowEdit_mulVec_of_ne (k j l : ι) (a : R) (v : ι → R)
    {i : ι} (hi : i ≠ l) : (rowEdit k j l a *ᵥ v) i = v i := by
  change rowEdit k j l a i ⬝ᵥ v = _
  simp only [rowEdit, ite_eq_right hi, single_dotProduct, one_mul]

theorem rowEdit_mulVec_one (k j l : ι) (a : R) :
    rowEdit k j l a *ᵥ (1 : ι → R) = 1 := by
  funext i
  by_cases hi : i = l
  · subst i
    simp only [rowEdit_mulVec_self, Pi.one_apply, sub_self, mul_zero, add_zero]
  · exact rowEdit_mulVec_of_ne k j l a _ hi

theorem rowEdit_mulVec_clock {k j l : ι} (a : R) {c : ι → R}
    (hk : c k = c l) (hj : c j = c l) :
    rowEdit k j l a *ᵥ c = c := by
  funext i
  by_cases hi : i = l
  · subst i
    simp only [rowEdit_mulVec_self, hk, hj, sub_self, mul_zero, add_zero]
  · exact rowEdit_mulVec_of_ne k j l a _ hi

/-- The explicit left inverse exchanges the two earlier roles and inverts a. -/
theorem rowEdit_inv_mul {k j l : ι} {a : R} (hk : k ≠ l) (hj : j ≠ l)
    (ha : a ≠ 0) : rowEdit j k l a⁻¹ * rowEdit k j l a = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext i
  by_cases hi : i = l
  · subst i
    simp only [rowEdit_mulVec_self, rowEdit_mulVec_of_ne _ _ _ _ _ hk,
      rowEdit_mulVec_of_ne _ _ _ _ _ hj]
    calc
      _ = v k + (a⁻¹ * a) * (v l - v k) := by ring
      _ = v l := by rw [inv_mul_cancel₀ ha]; ring
  · simp only [rowEdit_mulVec_of_ne _ _ _ _ _ hi]

theorem rowEdit_mul_inv {k j l : ι} {a : R} (hk : k ≠ l) (hj : j ≠ l)
    (ha : a ≠ 0) : rowEdit k j l a * rowEdit j k l a⁻¹ = 1 := by
  simpa only [inv_inv] using
    (rowEdit_inv_mul (k := j) (j := k) hj hk (inv_ne_zero ha))

omit [Fintype ι] in
theorem rowEdit_above {k j l : ι} (a : R) (hk : k < l) (hj : j < l)
    {i z : ι} (h : i < z) : rowEdit k j l a i z = 0 := by
  by_cases hi : i = l
  · subst i
    simp [rowEdit, ne_of_gt h, ne_of_gt (hk.trans h), ne_of_gt (hj.trans h)]
  · simp [rowEdit, hi, ne_of_gt h]

def editedMatrix (k j l : ι) (a : R) (A : Matrix ι ι R) : Matrix ι ι R :=
  rowEdit k j l a * A * rowEdit j k l a⁻¹

def editedWeights (k j l : ι) (a : R) (b : ι → R) : ι → R :=
  b ᵥ* rowEdit j k l a⁻¹

theorem editedMatrix_strict {A : Matrix ι ι R}
    (hA : ∀ i z, i ≤ z → A i z = 0)
    {k j l : ι} (hk : k < l) (hj : j < l) (a : R) :
    ∀ i z, i ≤ z → editedMatrix k j l a A i z = 0 := by
  have hleft : ∀ i z, i ≤ z → (rowEdit k j l a * A) i z = 0 := by
    intro i z hiz
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hiq : i < q
    · rw [rowEdit_above a hk hj hiq, zero_mul]
    · rw [hA q z ((le_of_not_gt hiq).trans hiz), mul_zero]
  intro i z hiz
  unfold editedMatrix
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hqz : q < z
  · rw [rowEdit_above a⁻¹ hj hk hqz, mul_zero]
  · rw [hleft i q (hiz.trans (le_of_not_gt hqz)), zero_mul]

theorem editedMatrix_intertwine (A : Matrix ι ι R) {k j l : ι} {a : R}
    (hk : k ≠ l) (hj : j ≠ l) (ha : a ≠ 0) (v : ι → R) :
    editedMatrix k j l a A *ᵥ (rowEdit k j l a *ᵥ v) =
      rowEdit k j l a *ᵥ (A *ᵥ v) := by
  simp only [editedMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    rowEdit_inv_mul hk hj ha, Matrix.mul_one]

theorem editedWeights_pairing (b : ι → R) {k j l : ι} {a : R}
    (hk : k ≠ l) (hj : j ≠ l) (ha : a ≠ 0) (v : ι → R) :
    editedWeights k j l a b ⬝ᵥ (rowEdit k j l a *ᵥ v) = b ⬝ᵥ v := by
  rw [editedWeights, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    rowEdit_inv_mul hk hj ha, Matrix.vecMul_one]

theorem editedMatrix_clock (A : Matrix ι ι R) {k j l : ι} {a : R}
    (hk : k ≠ l) (hj : j ≠ l) (ha : a ≠ 0)
    (hck : (A *ᵥ (1 : ι → R)) k = (A *ᵥ (1 : ι → R)) l)
    (hcj : (A *ᵥ (1 : ι → R)) j = (A *ᵥ (1 : ι → R)) l) :
    editedMatrix k j l a A *ᵥ (1 : ι → R) = A *ᵥ (1 : ι → R) := by
  calc
    _ = editedMatrix k j l a A *ᵥ (rowEdit k j l a *ᵥ (1 : ι → R)) := by
      rw [rowEdit_mulVec_one]
    _ = rowEdit k j l a *ᵥ (A *ᵥ (1 : ι → R)) :=
      editedMatrix_intertwine A hk hj ha _
    _ = _ := rowEdit_mulVec_clock a hck hcj


/-- Rows which have no coefficient at the edited coordinate are unchanged. -/
theorem vecMul_rowEdit_of_zero (k j l : ι) (a : R) {b : ι → R}
    (hb : b l = 0) : b ᵥ* rowEdit k j l a = b := by
  have e (v : ι → R) : (b ᵥ* rowEdit k j l a) ⬝ᵥ v = b ⬝ᵥ v := by
    rw [← Matrix.dotProduct_mulVec]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = l
    · subst i
      simp only [hb, zero_mul]
    · rw [rowEdit_mulVec_of_ne k j l a _ hi]
  funext i
  simpa only [dotProduct_single, mul_one] using e (Pi.single i 1)

theorem editedMatrix_before {A : Matrix ι ι R}
    (hA : ∀ i z, i ≤ z → A i z = 0)
    (k j l : ι) (a : R) {i : ι} (hi : i < l) :
    editedMatrix k j l a A i = A i := by
  have hrow : (rowEdit k j l a * A) i = A i := by
    funext z
    change rowEdit k j l a i ⬝ᵥ (fun q => A q z) = _
    simp only [rowEdit, ite_eq_right (ne_of_lt hi), single_dotProduct, one_mul]
  change ((rowEdit k j l a * A) i ᵥ* rowEdit j k l a⁻¹) = A i
  rw [hrow, vecMul_rowEdit_of_zero j k l a⁻¹ (hA i l (le_of_lt hi))]

theorem single_vecMul_rowEdit (k j l : ι) (a ω : R) :
    Pi.single l ω ᵥ* rowEdit k j l a =
      ω • Pi.single j 1 + (ω * a) • (Pi.single l 1 - Pi.single k 1) := by
  funext i
  change Pi.single l ω ⬝ᵥ (fun q => rowEdit k j l a q i) = _
  simp only [single_dotProduct, rowEdit, eq_self, ite_true, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The prescribed same-clock weight component moves entirely to the final row. -/
theorem editedWeights_at_anchor {k j l : ι} {a : R}
    (hk : k ≠ l) (hj : j ≠ l) (ha : a ≠ 0)
    {b₀ : ι → R} (hb₀ : b₀ l = 0) (ω : R) :
    editedWeights k j l a
      (b₀ + (ω • Pi.single j 1 + (ω * a) • (Pi.single l 1 - Pi.single k 1))) =
        b₀ + Pi.single l ω := by
  rw [← single_vecMul_rowEdit k j l a ω, editedWeights, Matrix.add_vecMul,
    vecMul_rowEdit_of_zero j k l a⁻¹ hb₀, Matrix.vecMul_vecMul,
    rowEdit_mul_inv hk hj ha, Matrix.vecMul_one]

private theorem rowEdit_mul_eq_pair (k j l : ι) (a : R) {v w : ι → R}
    (hv : v k = v l) (hw : w k = w l) :
    rowEdit k j l a *ᵥ (v * w) =
      (rowEdit k j l a *ᵥ v) * (rowEdit k j l a *ᵥ w) := by
  funext i
  by_cases hi : i = l
  · subst i
    simp only [rowEdit_mulVec_self, Pi.mul_apply, hv, hw, sub_self, mul_zero, add_zero]
  · simp only [rowEdit_mulVec_of_ne _ _ _ _ _ hi, Pi.mul_apply]

private theorem rowEdit_mul_const_right (k j l : ι) (a : R) {v w : ι → R}
    (hkw : w k = w l) (hjw : w j = w l) :
    rowEdit k j l a *ᵥ (v * w) =
      (rowEdit k j l a *ᵥ v) * (rowEdit k j l a *ᵥ w) := by
  funext i
  by_cases hi : i = l
  · subst i
    simp only [rowEdit_mulVec_self, Pi.mul_apply, hkw, hjw, sub_self, mul_zero, add_zero]
    ring
  · simp only [rowEdit_mulVec_of_ne _ _ _ _ _ hi, Pi.mul_apply]

private theorem rowEdit_mul_const_left (k j l : ι) (a : R) {v w : ι → R}
    (hkv : v k = v l) (hjv : v j = v l) :
    rowEdit k j l a *ᵥ (v * w) =
      (rowEdit k j l a *ᵥ v) * (rowEdit k j l a *ᵥ w) := by
  simpa only [mul_comm] using
    (rowEdit_mul_const_right k j l a (v := w) (w := v) hkv hjv)

private theorem eq_leaf_of_order_le_one (t : FiniteRootedTree)
    (ht : (t.order : ℕ) ≤ 1) : t = leaf := by
  cases t with
  | leaf => rfl
  | butcherProduct u v =>
    have hp := u.order.pos
    have hq := v.order.pos
    simp only [FiniteRootedTree.order, PNat.add_coe] at ht
    omega

omit [LinearOrder ι] in
private theorem phi_order_le_two (A : Matrix ι ι R) {i j : ι}
    (h : (A *ᵥ (1 : ι → R)) i = (A *ᵥ (1 : ι → R)) j)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 2) :
    Φ t A i = Φ t A j := by
  cases t with
  | leaf => rfl
  | butcherProduct u v =>
    have hp := u.order.pos
    have hq := v.order.pos
    simp only [FiniteRootedTree.order, PNat.add_coe] at ht
    have hu := eq_leaf_of_order_le_one u (by omega)
    have hv := eq_leaf_of_order_le_one v (by omega)
    subst u
    subst v
    simpa only [Φ, one_mul] using h

/-- True Butcher weight transport through the order cap.
The old pair need only agree two tree orders below the cap. -/
theorem phi_edited (A : Matrix ι ι R) {k j l : ι} {a : R}
    (hk : k ≠ l) (hj : j ≠ l) (ha : a ≠ 0)
    (hck : (A *ᵥ (1 : ι → R)) k = (A *ᵥ (1 : ι → R)) l)
    (hcj : (A *ᵥ (1 : ι → R)) j = (A *ᵥ (1 : ι → R)) l)
    {p : ℕ} (heq : ∀ t : FiniteRootedTree, (t.order : ℕ) + 2 ≤ p →
      Φ t A k = Φ t A l) (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ p) :
    Φ t (editedMatrix k j l a A) = rowEdit k j l a *ᵥ Φ t A := by
  induction t with
  | leaf => exact (rowEdit_mulVec_one k j l a).symm
  | butcherProduct u v ihu ihv =>
    have total : (u.order : ℕ) + (v.order : ℕ) ≤ p := by
      simpa only [FiniteRootedTree.order, PNat.add_coe] using ht
    have hp := u.order.pos
    have hq := v.order.pos
    have hu : (u.order : ℕ) ≤ p := by omega
    have hv : (v.order : ℕ) ≤ p := by omega
    simp only [Φ, ihu hu, ihv hv, editedMatrix_intertwine A hk hj ha]
    symm
    let e := leaf ◂ v
    have hsize : (e.order : ℕ) = 1 + (v.order : ℕ) := by
      simp only [e, FiniteRootedTree.order, PNat.add_coe, PNat.one_coe]
    have he : Φ e A = A *ᵥ Φ v A := by simp only [e, Φ, one_mul]
    rw [← he]
    by_cases hlo : (u.order : ℕ) + 2 ≤ p
    · by_cases hle : (e.order : ℕ) + 2 ≤ p
      · exact rowEdit_mul_eq_pair k j l a (heq u hlo) (heq e hle)
      · have hsmall : (u.order : ℕ) ≤ 2 := by omega
        exact rowEdit_mul_const_left k j l a
          (phi_order_le_two A hck u hsmall) (phi_order_le_two A hcj u hsmall)
    · have hsmall : (e.order : ℕ) ≤ 2 := by omega
      exact rowEdit_mul_const_right k j l a
        (phi_order_le_two A hck e hsmall) (phi_order_le_two A hcj e hsmall)


theorem phi_edited_of_ne (A : Matrix ι ι R) {k j l i : ι} {a : R}
    (hk : k ≠ l) (hj : j ≠ l) (ha : a ≠ 0)
    (hck : (A *ᵥ (1 : ι → R)) k = (A *ᵥ (1 : ι → R)) l)
    (hcj : (A *ᵥ (1 : ι → R)) j = (A *ᵥ (1 : ι → R)) l)
    {p : ℕ} (heq : ∀ t : FiniteRootedTree, (t.order : ℕ) + 2 ≤ p →
      Φ t A k = Φ t A l) (t : FiniteRootedTree)
    (ht : (t.order : ℕ) ≤ p) (hi : i ≠ l) :
    Φ t (editedMatrix k j l a A) i = Φ t A i := by
  rw [phi_edited A hk hj ha hck hcj heq t ht, rowEdit_mulVec_of_ne k j l a _ hi]

theorem hasOrder_edited_iff (A : Matrix ι ι R) (b : ι → R) {k j l : ι} {a : R}
    (hk : k ≠ l) (hj : j ≠ l) (ha : a ≠ 0)
    (hck : (A *ᵥ (1 : ι → R)) k = (A *ᵥ (1 : ι → R)) l)
    (hcj : (A *ᵥ (1 : ι → R)) j = (A *ᵥ (1 : ι → R)) l)
    {p : ℕ} (heq : ∀ t : FiniteRootedTree, (t.order : ℕ) + 2 ≤ p →
      Φ t A k = Φ t A l) :
    HasOrder p (editedMatrix k j l a A) (editedWeights k j l a b) ↔ HasOrder p A b := by
  constructor
  · intro h t ht
    simpa only [phi_edited A hk hj ha hck hcj heq t ht,
      editedWeights_pairing b hk hj ha] using h t ht
  · intro h t ht
    simpa only [phi_edited A hk hj ha hck hcj heq t ht,
      editedWeights_pairing b hk hj ha] using h t ht

end RKResearch.Certified.NearOrderClockReanchor
