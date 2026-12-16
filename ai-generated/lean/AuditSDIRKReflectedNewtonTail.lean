module

import RKCert.ReviewedNative.NewtonTailConstruction
import RKCert.ReviewedNative.SignedSampleMomentBank
import Lean.Elab.Tactic.Omega

open RKResearch FiniteRootedTree RKResearch.Certified RKResearch.Certified.NewtonTail
  RKResearch.Certified.TwoOrderMomentTail RKResearch.Certified.TwoDonorDense
  RKResearch.Certified.MixedMomentSampleDecoder
open scoped Matrix FiniteRootedTree

variable {K ι η : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] {n : ℕ}
    {A : Matrix ι ι K} {b : ι → K}

/-- The two-donor n+1 decoder pays an actual p=2n+1 tail using just
n−1 trailing Newton pivots. Neither an inverse nor any G/H or
old-feed equation is supplied. The true protected head remains. -/
private theorem odd_reflected_from_negative_donors (size : 1 ≤ n)
    (hold : HasOrder (2*n-1) A b)
    (sample : Fin 2 → ι) (pure : ∀ i, PureAt A (sample i) (n+1))
    (distinct : Function.Injective (clocks A ∘ sample))
    (negative : ∀ i, clocks A (sample i) < 0)
    (γ : K) (paid : γ ≠ 0) (w c : η ⊕ Fin (n-1) → K)
    (knots : c ∘ Sum.inr = reflectedSite γ)
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j < 2*n+1 → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (E : Matrix η η K) (ediag : ∀ i, E i i = 0) (Uhead : Matrix η ι K)
    (early : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ n+1 →
      Uhead *ᵥ normalized A t + (γ • 1 + E) *ᵥ ((c ∘ Sum.inl)^((t.order : ℕ)-1)) =
        ((1/(t.order : K)) : K) • (c ∘ Sum.inl)^(t.order : ℕ)) :
    ∃ (U : Matrix (η ⊕ Fin (n-1)) ι K) (B : Matrix (η ⊕ Fin (n-1)) (η ⊕ Fin (n-1)) K),
      (∀ i k, U (Sum.inl i) k = Uhead i k) ∧
      (∀ i, B i i = γ) ∧ tail (clocks (tableau A U B)) = c ∧
      HasOrder (2*n+1) (tableau A U B) (Sum.elim 0 w) := by
  have pay (j : Fin (n-1)) : n+1+j.val ≤ 2*n-1 := by
    have := j.isLt
    omega
  have enough : n+1 ≤ n-1+Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨D, decode⟩ := exists_decoder_of_nonpositive_bank hold pay sample pure distinct
    (fun i => (negative i).le) enough
  have horder : HasOrder (2*n+1-2) A b := by
    simpa only [show 2*n+1-2=2*n-1 by omega] using hold
  obtain ⟨U,B,hU,_,_,_,hdiag,hc,h⟩ := exists_reflected_newton_tail
    (a:=n-1) (q:=n) (p:=2*n+1) horder (by omega) (by omega) (by omega)
    D decode γ paid w c knots nonzero quad E ediag Uhead early
  exact ⟨U,B,hU,hdiag,hc,h⟩

#check @exists_reverse_strictBlock
#check @decodedBaseFeed_hits_column
#check @exists_corrected_feed
#check @exists_reflected_power_adjoints
#check @exists_reflected_newton_tail
#check @odd_reflected_from_negative_donors

#print axioms suffixCorrection_keeps_head
#print axioms suffixCorrection_keeps_column
#print axioms exists_reverse_strictBlock
#print axioms reflectedTarget_scalar
#print axioms decodedBaseFeed_hits_column
#print axioms exists_corrected_feed
#print axioms exists_reflected_power_adjoints
#print axioms exists_reflected_newton_tail
#print axioms odd_reflected_from_negative_donors
