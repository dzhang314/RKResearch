module

public import RKCert.ReviewedNative.NewtonTailPowerAdjoints
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Construct a protected reflected Newton tail from paid clocks -/

namespace RKResearch.Certified.NewtonTail

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail
open scoped Matrix FiniteRootedTree

variable {ι η K : Type*} [Field K] [CharZero K] [Fintype ι] [Fintype η]
    [DecidableEq η] {a p q : ℕ}

omit [Fintype ι] [Fintype η] [DecidableEq η] [CharZero K] in
/-- The grid of p+1 reflected sites needs no denominator beyond
2 and the differences at most p. -/
theorem reflectedSite_injective_of_paid_casts_up_to (γ : K) (paid : γ ≠ 0)
    (two : 2≤p) (range : a≤p+1) (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0) :
    Function.Injective (reflectedSite (a:=a) γ) := by
  intro i j eq
  have hi := i.isLt
  have hj := j.isLt
  have stop : (2*(i.val : K)+1)*γ = (2*(j.val : K)+1)*γ := sub_right_inj.mp eq
  have twice : 2*(i.val : K) = 2*(j.val : K) :=
    add_right_cancel (mul_right_cancel₀ paid stop)
  have same := mul_left_cancel₀ (den 2 (by omega) (by omega)) twice
  apply Fin.ext
  by_contra diff
  rcases lt_or_gt_of_ne diff with less | more
  · exact den (j.val-i.val) (by omega) (by omega)
      (by rw [Nat.cast_sub less.le, same, sub_self])
  · exact den (i.val-j.val) (by omega) (by omega)
      (by rw [Nat.cast_sub more.le, same, sub_self])

omit [Fintype ι] [Fintype η] [DecidableEq η] [CharZero K] in
theorem reflectedSite_injective_of_paid_casts (γ : K) (paid : γ ≠ 0)
    (range : a<p) (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0) :
    Function.Injective (reflectedSite (a:=a) γ) := by
  intro i j equal
  have iv := i.isLt
  exact reflectedSite_injective_of_paid_casts_up_to γ paid (by omega) (by omega) den equal

omit [CharZero K] in
/-- Complete the genuine tail matrices from a quadrature, a base rooted
decoder, and the displayed paid action on the protected early rows.
No new-block or old-feed adjoint equation is an input. The completed
tail retains exactly those early rows, has literal common diagonal,
and is causal on the reverse-indexed trailing pivots. -/
theorem exists_reflected_newton_tail_of_paid_casts {A : Matrix ι ι K} {b : ι → K}
    (hold : HasOrder (p-2) A b) (width : q+a < p)
    (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0)
    (split : p ≤ 2*(q+1)+2) (range : p ≤ (q+1)+a+1)
    (D : Matrix (Fin (q+1)) ι K) (decode : IsDecoder A q D)
    (γ : K) (paid : γ ≠ 0) (w c : η ⊕ Fin a → K)
    (knots : c ∘ Sum.inr = reflectedSite γ)
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j < p → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (E : Matrix η η K) (ediag : ∀ i, E i i = 0) (Uhead : Matrix η ι K)
    (early : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q+1 →
      Uhead *ᵥ normalized A t + (γ • 1 + E) *ᵥ ((c ∘ Sum.inl)^((t.order : ℕ)-1)) =
        ((1/(t.order : K)) : K) • (c ∘ Sum.inl)^(t.order : ℕ)) :
    ∃ (U : Matrix (η ⊕ Fin a) ι K) (B : Matrix (η ⊕ Fin a) (η ⊕ Fin a) K),
      (∀ i k, U (Sum.inl i) k = Uhead i k) ∧
      (∀ i j, B (Sum.inl i) (Sum.inl j) = (γ • 1 + E) i j) ∧
      (∀ i j, B (Sum.inl i) (Sum.inr j) = 0) ∧
      (∀ i j : Fin a, j < i → B (Sum.inr i) (Sum.inr j) = 0) ∧
      (∀ i, B i i = γ) ∧
      tail (clocks (tableau A U B)) = c ∧
      HasOrder p (tableau A U B) (Sum.elim 0 w) := by
  have distinct : Function.Injective (c ∘ Sum.inr) := knots ▸ reflectedSite_injective_of_paid_casts γ paid (by omega) den
  obtain ⟨S,hS,keepS,head0,late0⟩ := exists_reverse_strictBlock w c distinct nonzero E
  let B : Matrix (η ⊕ Fin a) (η ⊕ Fin a) K := γ • 1 + S
  obtain ⟨G,H,hG,gbound,hbound,full⟩ := exists_reflected_power_adjoints_of_paid_casts γ (fun k pos bound => den k pos (by omega)) w c knots S hS
  have keepB (i j : η) : B (Sum.inl i) (Sum.inl j) = (γ • 1 + E) i j := by
    by_cases eq : i = j
    · subst j
      simp [B, keepS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [B, keepS, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne, eq]
  have zeroB (i : η) (j : Fin a) : B (Sum.inl i) (Sum.inr j) = 0 := by
    simp [B, head0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (Sum.inl_ne_inr (a:=i) (b:=j))]
  let Dh := decodedBaseFeed c B D
  let U₀ : Matrix (η ⊕ Fin a) ι K := fun i => Sum.elim Uhead (Dh ∘ Sum.inr) i
  have low (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q+1) :
      U₀ *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
        ((1/(t.order : K)) : K) • c^(t.order : ℕ) := by
    funext i
    cases i with
    | inl i =>
      have step : (B *ᵥ (c^((t.order : ℕ)-1))) (Sum.inl i) =
          ((γ • 1 + E) *ᵥ ((c ∘ Sum.inl)^((t.order : ℕ)-1))) i := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, keepB, zeroB,
          Pi.pow_apply, zero_mul, Finset.sum_const_zero, add_zero, Function.comp_apply]
      rw [Pi.add_apply, step]
      exact congrFun (early t ht) i
    | inr i =>
      exact congrFun (decodedBaseFeed_hits_column decode B c t ht) (Sum.inr i)
  obtain ⟨U, keepU, feed,⟨adj⟩⟩ :=
    exists_corrected_feed_of_paid_casts hold width den quad distinct nonzero hG gbound hbound full U₀ low
  have clock : tail (clocks (tableau A U B)) = c := by
    unfold clocks
    rw [tail_action_of_field]
    have lf := feed leaf (by change 1≤q+1; omega)
    simpa [head,tail,normalized_leaf,order] using lf
  refine ⟨U,B,keepU,keepB,zeroB,?_,?_,clock,
    tail_hasOrder_of_paid_ranges den split range hold quad feed adj⟩
  · intro i j h
    have ne : (Sum.inr i : η ⊕ Fin a) ≠ Sum.inr j := fun e => (ne_of_gt h) (Sum.inr.inj e)
    simp [B, late0 i j h.le, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne ne]
  · rintro (i | i)
    · rw [keepB]
      simp [ediag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [B, late0 i i le_rfl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem exists_reflected_newton_tail {A : Matrix ι ι K} {b : ι → K}
    (hold : HasOrder (p-2) A b) (width : q+a < p)
    (split : p ≤ 2*(q+1)+2) (range : p ≤ (q+1)+a+1)
    (D : Matrix (Fin (q+1)) ι K) (decode : IsDecoder A q D)
    (γ : K) (paid : γ ≠ 0) (w c : η ⊕ Fin a → K)
    (knots : c ∘ Sum.inr = reflectedSite γ)
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j < p → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (E : Matrix η η K) (ediag : ∀ i, E i i = 0) (Uhead : Matrix η ι K)
    (early : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q+1 →
      Uhead *ᵥ normalized A t + (γ • 1 + E) *ᵥ ((c ∘ Sum.inl)^((t.order : ℕ)-1)) =
        ((1/(t.order : K)) : K) • (c ∘ Sum.inl)^(t.order : ℕ)) :
    ∃ (U : Matrix (η ⊕ Fin a) ι K) (B : Matrix (η ⊕ Fin a) (η ⊕ Fin a) K),
      (∀ i k, U (Sum.inl i) k = Uhead i k) ∧
      (∀ i j, B (Sum.inl i) (Sum.inl j) = (γ • 1 + E) i j) ∧
      (∀ i j, B (Sum.inl i) (Sum.inr j) = 0) ∧
      (∀ i j : Fin a, j < i → B (Sum.inr i) (Sum.inr j) = 0) ∧
      (∀ i, B i i = γ) ∧
      tail (clocks (tableau A U B)) = c ∧
      HasOrder p (tableau A U B) (Sum.elim 0 w) :=
  exists_reflected_newton_tail_of_paid_casts hold width (fun _ pos _ => Nat.cast_ne_zero.mpr pos.ne')
    split range D decode γ paid w c knots nonzero quad E ediag Uhead early

end RKResearch.Certified.NewtonTail
