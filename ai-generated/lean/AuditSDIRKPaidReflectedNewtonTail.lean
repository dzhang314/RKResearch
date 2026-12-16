module

import RKCert.ReviewedNative.NewtonTailConstruction
import RKCert.ReviewedNative.PaidPinnedClockQuadrature
import RKCert.ReviewedNative.PaidMixedSampleDecoder
import Mathlib.Algebra.Field.ZMod
import Lean.Elab.Tactic.Omega

open RKResearch FiniteRootedTree RKResearch.Certified.NewtonTail
  RKResearch.Certified.TwoOrderMomentTail RKResearch.Certified.TwoDonorDense
  RKResearch.Certified.MixedMomentSampleDecoder RKResearch.Certified.ParametricNodalMoments
  RKResearch.Certified.PaidPinnedClockQuadrature
open scoped Matrix FiniteRootedTree

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private abbrev F := ZMod 23
private def pins : Fin 2 → F := reflectedSite 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι F} {b : ι → F}

/-- Actual paid positive-characteristic order-seven extension.
The old order-five tableau has two literal size-four pure sites
with invertible chosen Gram. Both reflected pivot rows, all seven
output clocks and weights, and the fresh eighth-bush defect are paid
internally. This client chooses the unprotected head. -/
private theorem exact_zmod23_reflected_extension (hold : HasOrder 5 A b)
    (sample : Fin 2 → ι) (pure : ∀ i, PureAt A (sample i) 4)
    (distinct : Function.Injective (clocks A ∘ sample))
    (unit : IsUnit (sampleGram Finset.univ (clocks A ∘ sample) 1).det) :
    ∃ (U : Matrix (Fin 5 ⊕ Fin 2) ι F) (B : Matrix (Fin 5 ⊕ Fin 2) (Fin 5 ⊕ Fin 2) F)
      (w : Fin 5 ⊕ Fin 2 → F),
      (∀ i j, B (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin 5) (Fin 5) F) i j) ∧
      (∀ i j, B (Sum.inl i) (Sum.inr j) = 0) ∧
      (∀ i j : Fin 2, j < i → B (Sum.inr i) (Sum.inr j) = 0) ∧
      (∀ i, B i i = 1) ∧ HasOrder 7 (tableau A U B) (Sum.elim 0 w) ∧
        ¬HasOrder 8 (tableau A U B) (Sum.elim 0 w) := by
  have pay (i : Fin (1+1)) : 3+1+i.val≤5 := by
    have := i.isLt
    omega
  obtain ⟨D,decode⟩ := exists_paid_decoder_of_sampleGram (q:=3) (r:=1)
    hold (by decide) pay sample pure distinct (by decide) unit
  have pinInj : Function.Injective pins := by decide
  have capacity : Fintype.card (Fin 2) < Fintype.card (Fin 5) := by decide
  have paidQuad : ((Fintype.card (Fin 2 ⊕ Fin 5)).factorial : F) ≠ 0 := by decide
  have wide : 3 * Fintype.card (Fin 2 ⊕ Fin 5)+1 < (Finset.univ : Finset F).card := by decide
  obtain ⟨x,w₀,_,_,hnz,quad₀,unpaid⟩ :=
    exists_paid_pinned_quadrature_on_box pins pinInj capacity paidQuad Finset.univ wide
  let c : Fin 5 ⊕ Fin 2 → F := Sum.elim x pins
  let w : Fin 5 ⊕ Fin 2 → F := w₀ ∘ Sum.swap
  have count : Fintype.card (Fin 2 ⊕ Fin 5) = 7 := by decide
  have exchange (j : ℕ) : read w c j 1 =
      ∑ i : Fin 2 ⊕ Fin 5, w₀ i * (Sum.elim pins x i)^j := by
    simp [RKResearch.Certified.TwoOrderMomentTail.read,row,dotProduct,Fintype.sum_sum_type,c,w,add_comm]
  have quad (j : ℕ) (paid : j<7) : read w c j 1 = 1/((j+1 : ℕ) : F) := by
    rw [exchange]
    exact quad₀ j (by simpa only [count] using paid)
  have defect : read w c 7 1 ≠ 1/8 := by
    rw [exchange]
    rw [count] at unpaid
    exact unpaid
  have den (k : ℕ) (pos : 0<k) (small : k≤7) : (k : F) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial (m:=7) (by decide : (Nat.factorial 7 : F) ≠ 0) pos small
  let E : Matrix (Fin 5) (Fin 5) F := 0
  let Uhead := decodedBaseFeed x ((1:F) • 1 + E) D
  have early := decodedBaseFeed_hits_column decode ((1:F) • 1 + E) x
  obtain ⟨U,B,_,headB,zeroB,reverseB,diag,clocks_eq,good⟩ :=
    exists_reflected_newton_tail_of_paid_casts (a:=2) (q:=3) (p:=7) hold
      (by decide) den (by decide) (by decide) D decode 1 one_ne_zero w c rfl
      (fun i => hnz (Sum.inl i)) quad E (fun _ => rfl) Uhead early
  refine ⟨U,B,w,fun i j => by simpa [E] using headB i j,zeroB,reverseB,diag,good,?_⟩
  intro next
  have need := moment_of_paid_factorial (p:=8) next (by decide) leaf 7 (by decide)
  have actual : read (Sum.elim 0 w) (clocks (tableau A U B)) 7 1 = 1/8 := by
    rw [read_eq_moment_of_field]
    simpa only [normalized_leaf, show (leaf.order : ℕ) = 1 from rfl,
      show (((1 + 7 : ℕ) : F)) = 8 from by decide] using need
  have component (i : Fin 5 ⊕ Fin 2) : clocks (tableau A U B) (Sum.inr i) = c i :=
    congrFun clocks_eq i
  have same : read (Sum.elim 0 w) (clocks (tableau A U B)) 7 1 = read w c 7 1 := by
    simp [RKResearch.Certified.TwoOrderMomentTail.read,row,dotProduct,Fintype.sum_sum_type,component]
  rw [same] at actual
  exact defect actual

#check @reflectedTarget_scalar_of_paid_casts
#check @exists_corrected_feed_of_paid_casts
#check @exists_reflected_power_adjoints_of_paid_casts
#check @exists_reflected_newton_tail_of_paid_casts
#check @exact_zmod23_reflected_extension

#print axioms reflectedTarget_scalar_of_paid_casts
#print axioms reflected_scalar_of_sum_of_paid_casts
#print axioms exists_corrected_feed_of_paid_casts
#print axioms exists_reflected_power_adjoints_of_paid_casts
#print axioms exists_reflected_newton_tail_of_paid_casts
#print axioms exact_zmod23_reflected_extension
