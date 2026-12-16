module

import RKCert.ReviewedNative.PinnedClockQuadrature
import RKCert.ReviewedNative.NewtonTailConstruction
import RKCert.ReviewedNative.SignedSampleMomentBank
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

open RKResearch FiniteRootedTree RKResearch.Certified RKResearch.Certified.NewtonTail
  RKResearch.Certified.TwoOrderMomentTail RKResearch.Certified.TwoDonorDense
  RKResearch.Certified.MixedMomentSampleDecoder RKResearch.Certified.ParametricNodalMoments
  RKResearch.Certified.PinnedClockQuadrature
open scoped Matrix FiniteRootedTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℚ} {b : ι → ℚ} {n : ℕ}

/-- A literal exact rational odd extension, using the unprotected
choice of early rows. The input is ordinary order 2n−1 and two
negative original donors through size n+1. No supplied quadrature,
matrix inverse, adjoint equations, or next-order witness is used. -/
private theorem exact_odd_reflected_extension (size : 1 ≤ n) (hold : HasOrder (2*n-1) A b)
    (sample : Fin 2 → ι) (pure : ∀ i, PureAt A (sample i) (n+1))
    (distinct : Function.Injective (clocks A ∘ sample))
    (negative : ∀ i, clocks A (sample i) < 0) (γ : ℚ) (paid : γ ≠ 0) :
    ∃ (U : Matrix (Fin (n+2) ⊕ Fin (n-1)) ι ℚ)
      (B : Matrix (Fin (n+2) ⊕ Fin (n-1)) (Fin (n+2) ⊕ Fin (n-1)) ℚ)
      (w : Fin (n+2) ⊕ Fin (n-1) → ℚ),
      (∀ i, B i i = γ) ∧
      HasOrder (2*n+1) (tableau A U B) (Sum.elim 0 w) ∧
      ¬HasOrder (2*n+2) (tableau A U B) (Sum.elim 0 w) := by
  have pay (j : Fin (n-1)) : n+1+j.val ≤ 2*n-1 := by
    have := j.isLt
    omega
  have enough : n+1 ≤ n-1+Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨D,decode⟩ := exists_decoder_of_nonpositive_bank hold pay sample pure distinct
    (fun i => (negative i).le) enough
  let v : Fin (n-1) → ℚ := reflectedSite γ
  have injective : Function.Injective v := by
    intro i j h
    apply Fin.ext
    apply Nat.cast_injective (R:=ℚ)
    have line : (2*(i.val : ℚ)+1)*γ = (2*(j.val : ℚ)+1)*γ := sub_right_inj.mp h
    have e := mul_right_cancel₀ paid line
    linarith
  have capacity : Fintype.card (Fin (n-1)) < Fintype.card (Fin (n+2)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨x,w₀,_,_,hnz,paidQuad,unpaid⟩ :=
    exists_rational_pinned_quadrature v injective capacity
  let c : Fin (n+2) ⊕ Fin (n-1) → ℚ := Sum.elim x v
  let w : Fin (n+2) ⊕ Fin (n-1) → ℚ := w₀ ∘ Sum.swap
  have cf : Fintype.card (Fin (n-1) ⊕ Fin (n+2)) = 2*n+1 := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have exchange (j : ℕ) : read w c j 1 =
      ∑ i : Fin (n-1) ⊕ Fin (n+2), w₀ i * (Sum.elim v x i)^j := by
    simp [TwoOrderMomentTail.read,row,dotProduct,Fintype.sum_sum_type,c,w,add_comm]
  have quad (j : ℕ) (hj : j < 2*n+1) : read w c j 1 = 1 / ((j+1 : ℕ) : ℚ) := by
    rw [exchange]
    exact paidQuad j (by simpa only [cf] using hj)
  have defective : read w c (2*n+1) 1 ≠ 1 / ((2*n+1+1 : ℕ) : ℚ) := by
    rw [exchange]
    simpa only [cf] using unpaid
  have old : HasOrder (2*n+1-2) A b := by
    simpa only [show 2*n+1-2=2*n-1 by omega] using hold
  let E : Matrix (Fin (n+2)) (Fin (n+2)) ℚ := 0
  let Uhead := decodedBaseFeed x (γ • 1 + E) D
  have early := decodedBaseFeed_hits_column decode (γ • 1 + E) x
  obtain ⟨U,B,_,_,_,_,diag,clk,done⟩ := exists_reflected_newton_tail
    (a:=n-1) (q:=n) (p:=2*n+1) old (by omega) (by omega) (by omega)
    D decode γ paid w c rfl (fun i => hnz (Sum.inl i)) quad E (fun _ => rfl) Uhead early
  refine ⟨U,B,w,diag,done,?_⟩
  intro next
  have m := moment next leaf (2*n+1) (by change 1+(2*n+1) ≤ 2*n+2; omega)
  have mg : read (Sum.elim 0 w) (clocks (tableau A U B)) (2*n+1) 1 =
      1 / ((2*n+1+1 : ℕ) : ℚ) := by
    rw [read_eq_moment]
    simpa only [normalized_leaf,show (leaf.order : ℕ)=1 from rfl,Nat.add_comm 1 (2*n+1)] using m
  have component (i : Fin (n+2) ⊕ Fin (n-1)) :
      clocks (tableau A U B) (Sum.inr i) = c i := congrFun clk i
  have same : read (Sum.elim 0 w) (clocks (tableau A U B)) (2*n+1) 1 =
      read w c (2*n+1) 1 := by
    simp [TwoOrderMomentTail.read,row,dotProduct,Fintype.sum_sum_type,component]
  rw [same] at mg
  exact defective mg

#check @hullMoment_eval
#check @hullMoment_coeff
#check @pinnedMomentGates_live
#check @exists_rational_pinned_quadrature
#check @exact_odd_reflected_extension

#print axioms hullMoment_eval
#print axioms hullMoment_coeff
#print axioms hullMoment_degree_charge
#print axioms mass_hullMoment_ne_zero
#print axioms pinnedMomentGates_live
#print axioms nodal_next_monomial_ne
#print axioms exists_rational_pinned_quadrature
#print axioms exact_odd_reflected_extension
