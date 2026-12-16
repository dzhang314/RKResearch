module

import RKCert.ReviewedNative.PaidMixedSampleDecoder
import RKCert.ReviewedNative.SignedSampleMomentBank
import Mathlib.Algebra.Field.ZMod
import Lean.Elab.Tactic.Omega

open RKResearch FiniteRootedTree RKResearch.Certified.TwoDonorDense
  RKResearch.Certified.TwoOrderMomentTail RKResearch.Certified.MixedMomentSampleDecoder
  RKResearch.Certified.ParametricNodalMoments Polynomial
open scoped Matrix Polynomial

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
    {A : Matrix ι ι (ZMod 19)} {b : ι → ZMod 19}
    {U : Matrix η ι (ZMod 19)} {B : Matrix η η (ZMod 19)}

/-- Actual finite-characteristic prefix decoder, assuming ordinary
order five on the old method and two genuine pure sampled sites
through size four. The two-row Gram receipt is evaluated at those
same physical clocks; the decoded rows have no later unselected tap. -/
private theorem zmod19_two_sample_rooted_decoder (hold : HasOrder 5 A b)
    (sample : Fin 2 → ι ⊕ η) (pure : ∀ i, PureAt (tableau A U B) (sample i) 4)
    (distinct : Function.Injective (clocks (tableau A U B) ∘ sample))
    (gate : MvPolynomial.eval (clocks (tableau A U B) ∘ sample)
      (sampleGramGate (Finset.univ : Finset (Fin 2)) 1) ≠ 0) :
    ∃ D : Matrix (Fin 4) (ι ⊕ η) (ZMod 19),
      IsDecoder (tableau A U B) 3 D ∧
      (∀ j : η, (∀ i, sample i ≠ Sum.inr j) → ∀ k, D k (Sum.inr j) = 0) ∧
      (∀ t : FiniteRootedTree, (t.order : ℕ) ≤ 4 →
        polynomialDecoder D (normalized (tableau A U B) t) = X^((t.order : ℕ)-1)) := by
  have paid : (Nat.factorial 5 : ZMod 19) ≠ 0 := by decide
  have pay (j : Fin (1+1)) : 3+1+j.val ≤ 5 := by
    have := j.isLt
    omega
  have size : 3+1 ≤ (1+1)+Fintype.card (Fin 2) := by decide
  have unit := sampleGram_unit_at_gate _ _ _ gate
  obtain ⟨D,hD,keep⟩ := exists_paid_prefix_decoder_of_sampleGram
    (q:=3) (r:=1) hold paid pay sample pure distinct size unit
  exact ⟨D,hD,keep,fun t ht => polynomialDecoder_normalized hD t ht⟩

#check @scalarBank_injective_of_nodal_square
#check @scalarBank_leftInverse_of_nonpositive
#check @exists_decoder_of_nonpositive_prefix
#check @scalarBank_injective_of_nodal_functional
#check @scalarBank_leftInverse_of_sampleGram
#check @exists_paid_decoder_of_sampleGram
#check @exists_paid_prefix_decoder_of_sampleGram
#check @zmod19_two_sample_rooted_decoder

#print axioms scalarBank_injective_of_nodal_square
#print axioms scalarBank_leftInverse_of_nonpositive
#print axioms exists_decoder_of_nonpositive_prefix
#print axioms scalarBank_injective_of_nodal_functional
#print axioms sampleGram_quotient_kernel
#print axioms scalarBank_leftInverse_of_sampleGram
#print axioms moment_of_paid_factorial
#print axioms exists_paid_decoder_of_sampleGram
#print axioms exists_paid_prefix_decoder_of_sampleGram
#print axioms zmod19_two_sample_rooted_decoder
