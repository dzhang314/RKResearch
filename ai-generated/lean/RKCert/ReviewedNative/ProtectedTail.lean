module

public import RKCert.ReviewedNative.TailMatrixReceipts

@[expose] public section

/-! A protected chronological receiver may have one more local grade
than is needed on the whole block. It is exported as an actual physical
donor for the next symbolic continuation. -/

namespace RKResearch.Certified.TwoOrderMomentTail

open FiniteRootedTree TwoDonorDense
open scoped Matrix FiniteRootedTree BigOperators

variable {ι η K : Type*} [Fintype ι] [Fintype η] [Field K] [CharZero K]

theorem protected_pure {q : ℕ} (hq : 1 ≤ q)
    {A : Matrix ι ι K} {U : Matrix η ι K} {B : Matrix η η K} {c : η → K}
    (hfeed : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q →
      U *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
      ((1 / (t.order : K)) : K) • c^(t.order : ℕ))
    (i : η)
    (htop : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q+1 →
      (U *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1))) i =
      c i ^ (t.order : ℕ) / (t.order : K)) :
    PureAt (tableau A U B) (Sum.inr i) (q+2) := by
  have hc := congrFun (tail_clocks_from_feed hq hfeed) i
  change clocks (tableau A U B) (Sum.inr i) = c i at hc
  intro t ht
  rw [hc]
  cases t with
  | leaf => simp [normalized_leaf, order]
  | butcherProduct t u =>
    have hT := t.order.pos
    have hU := u.order.pos
    have hs : ((t ◂ u).order : ℕ) = (t.order : ℕ)+(u.order : ℕ) := rfl
    have he : ((t ◂ u).order : ℕ)-1 = (t.order : ℕ)-1+(u.order : ℕ) := by omega
    have hne : (u.order : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heval : (u.order : K) * (c i ^ (u.order : ℕ)/(u.order : K)) = c i ^ (u.order : ℕ) := by
      rw [mul_comm, div_mul_cancel₀ _ hne]
    rw [normalized_join]
    change (tail (normalized (tableau A U B) t) *
      ((u.order : K) • tail (tableau A U B *ᵥ normalized (tableau A U B) u))) i = _
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [low_pure hfeed t (by omega), tail_action, head_normalized,
      low_pure hfeed u (by omega), htop u (by omega)]
    simp only [Pi.pow_apply]
    rw [heval, he, pow_add]

/-- A matrix with two chronological groups of observation rows. -/
def combineRows {ρ σ τ : Type*} (O : Matrix ρ τ K) (P : Matrix σ τ K) :
    Matrix (ρ ⊕ σ) τ K := fun i j => Sum.elim O P i j

set_option linter.unusedSectionVars false in
omit [CharZero K] in
/-- A head row with zero taps on the old strict-predecessor receipts
may use the full extra degree of the mixed observation rows alone. -/
theorem protected_bank_action {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {n : ℕ} {i : η} {x : ι → K} {j : Fin n}
    (F : Matrix η (ρ ⊕ σ) K)
    (O : Matrix ρ ι K) (P : Matrix σ ι K)
    (E : Matrix ρ (Fin n) K) (D : Matrix σ (Fin n) K)
    (hzero : ∀ k, F i (Sum.inr k) = 0)
    (hobs : O *ᵥ x = E.col j) :
    ((F * combineRows O P) *ᵥ x) i =
      (F * combineRows E D) i j := by
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fintype.sum_sum_type, combineRows,
    hzero, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have hh := congrFun hobs k
  change (∑ m, O k m * x m) = E k j at hh
  change F i (Sum.inl k) * (∑ m, O k m * x m) = F i (Sum.inl k) * E k j
  exact congrArg (fun u => F i (Sum.inl k)*u) hh

/-- A later tail does not change the actual local grade of an old stage. -/
theorem head_pureAt_iff {A : Matrix ι ι K} {U : Matrix η ι K} {B : Matrix η η K}
    (i : ι) (q : ℕ) : PureAt (tableau A U B) (Sum.inl i) q ↔ PureAt A i q := by
  have clk : clocks (tableau A U B) (Sum.inl i) = clocks A i := by
    simpa [clocks,head] using congrFun (head_action A U B (1 : ι ⊕ η → K)) i
  have norm (t : FiniteRootedTree) :
      normalized (tableau A U B) t (Sum.inl i) = normalized A t i :=
    congrFun (head_normalized A U B t) i
  constructor <;> intro h t ht <;> simpa only [norm,clk] using h t ht

/-- Correct strict-predecessor reads give an actual pure receiver;
the self tap is justified by induction on rooted size, not by a
purity hypothesis on the receiver or on the rest of the tail. -/
theorem pureAt_of_paid_predecessor [DecidableEq ι] {q : ℕ} {A : Matrix ι ι K}
    (i : ι) (γ : K)
    (paid : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q →
      (A i - Pi.single i γ) ⬝ᵥ normalized A t =
        clocks A i ^ (t.order : ℕ)/(t.order : K) - γ * clocks A i ^ ((t.order : ℕ)-1)) :
    PureAt A i (q+1) := by
  intro t
  induction t with
  | leaf => intro _; simp [normalized_leaf, order]
  | butcherProduct t u ihT ihU =>
    intro ht
    have hT := t.order.pos
    have hU := u.order.pos
    have hs : ((t ◂ u).order : ℕ) = (t.order : ℕ)+(u.order : ℕ) := rfl
    have he : ((t ◂ u).order : ℕ)-1 = (t.order : ℕ)-1+(u.order : ℕ) := by omega
    have hne : (u.order : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have read := paid u (by omega)
    rw [sub_dotProduct, single_dotProduct, ihU (by omega)] at read
    have actual : (A *ᵥ normalized A u) i = clocks A i ^ (u.order : ℕ)/(u.order : K) := by
      change A i ⬝ᵥ normalized A u = _
      exact sub_left_inj.mp read
    have val : (u.order : K) * (clocks A i ^ (u.order : ℕ)/(u.order : K)) =
        clocks A i ^ (u.order : ℕ) := by
      rw [mul_comm, div_mul_cancel₀ _ hne]
    rw [normalized_join, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      ihT (by omega), actual, val, he, pow_add]

/-- A row may use any actual decoder on the full stage coordinate
type. For a chronological head, the decoder acts on the allowed old
and already assigned coordinates; the displayed strict row is the
only feed identity needed for the new receiver. -/
theorem pureAt_of_decoded_predecessor [DecidableEq ι] {q : ℕ} {A : Matrix ι ι K}
    (i : ι) (γ : K) (D : Matrix (Fin (q+1)) ι K) (decoder : IsDecoder A q D)
    (paid : A i - Pi.single i γ =
      (fun k : Fin (q+1) => clocks A i ^ (k.val+1)/((k.val+1 : ℕ) : K) -
        γ * clocks A i ^ k.val) ᵥ* D) :
    PureAt A i (q+1) := by
  apply pureAt_of_paid_predecessor i γ
  intro t ht
  rw [paid, ← Matrix.dotProduct_mulVec, decoder t (by omega), dotProduct_single_one]
  dsimp only
  have age := t.order.pos
  rw [show (t.order : ℕ)-1+1=(t.order : ℕ) by omega]

#print axioms protected_pure
#print axioms protected_bank_action
end RKResearch.Certified.TwoOrderMomentTail
