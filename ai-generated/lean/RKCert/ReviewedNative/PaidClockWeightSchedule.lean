module

public import RKCert.ReviewedNative.PaidLeadingClockGates
public import RKCert.ReviewedNative.AffineClockQuadrature

@[expose] public section

/-! # Simultaneous placed clocks, then independent affine weights -/

namespace RKResearch.Certified.PaidClockWeightSchedule

open ParametricNodalMoments AffineClockQuadrature

variable {σ τ Lift K : Type*} [LinearOrder σ] [WellFoundedGT σ] [Finite σ]
    [Fintype τ] [Field K]

/-- Choose one simultaneous persistent-label clock tuple for all
scheduled mixed banks and genuine site lists. Each lift thereafter
uses one extra site, with its own independent next moment parameter.
The finite inventories need contain only differences actually used. -/
theorem exists_paid_clock_weight_schedule
    (bank : τ → Finset σ) (r : τ → ℕ) {P : ℕ}
    (within : ∀ t, (bank t).card+2*r t+1 ≤ P) (paid : (P.factorial : K) ≠ 0)
    (pairs : Finset (σ × σ)) (oriented : ∀ u ∈ pairs, u.1<u.2)
    (pins : Finset (σ × K)) (clockBox : σ → Finset K)
    (clockPay : ∀ i, (∑ t : τ, if i∈bank t then r t+1 else 0) +
      (pairs.filter fun u => u.1=i).card+(pins.filter fun u => u.1=i).card < (clockBox i).card)
    (order : Lift → ℕ)
    (placed : (t : Lift) → Fin (order t+1) → σ ⊕ K)
    (distinct : ∀ t, Function.Injective (placed t))
    (pairCovered : ∀ (t : Lift) (i j : Fin (order t+1)) (u v : σ),
      placed t i = Sum.inl u → placed t j = Sum.inl v → u<v → (u,v) ∈ pairs)
    (pinCovered : ∀ (t : Lift) (i j : Fin (order t+1)) (u : σ) (a : K),
      placed t i = Sum.inl u → placed t j = Sum.inr a → (u,a) ∈ pins)
    (weightBox : Lift → Finset K) (weightPay : ∀ t, order t+2 < (weightBox t).card) :
    ∃ x : σ → K, (∀ i, x i ∈ clockBox i) ∧
      (∀ t, MvPolynomial.eval x (sampleGramGate (bank t) (r t)) ≠ 0) ∧
      ∃ w : (t : Lift) → Fin (order t+1) → K,
        ∀ t, let c := Sum.elim x id ∘ placed t
          Function.Injective c ∧ (∀ i, w t i ≠ 0) ∧
          (∀ j<order t, ∑ i, w t i*c i^j = 1/((j+1 : ℕ) : K)) ∧
          (∑ i, w t i*c i^(order t)) ≠ 1/((order t+1 : ℕ) : K) := by
  classical
  obtain ⟨x,hx,hG,hP,hF⟩ := exists_paidGram_clocks_by_younger_charge bank r within paid
    pairs oriented pins clockBox clockPay
  let c (t : Lift) : Fin (order t+1) → K := Sum.elim x id ∘ placed t
  have cls (t : Lift) : Function.Injective (c t) := by
    intro i j equal
    apply distinct t
    cases hi : placed t i with
    | inl u =>
      cases hj : placed t j with
      | inl v =>
        have same : x u = x v := by simpa only [c,Function.comp_apply,hi,hj,Sum.elim_inl] using equal
        apply congrArg Sum.inl
        by_contra ne
        rcases lt_or_gt_of_ne ne with lt | gt
        · exact hP (u,v) (pairCovered t i j u v hi hj lt) same
        · exact hP (v,u) (pairCovered t j i v u hj hi gt) same.symm
      | inr v =>
        have same : x u = v := by
          simpa only [c,Function.comp_apply,hi,hj,Sum.elim_inl,Sum.elim_inr,id_eq] using equal
        exact (hF (u,v) (pinCovered t i j u v hi hj) same).elim
    | inr u =>
      cases hj : placed t j with
      | inl v =>
        have same : u = x v := by
          simpa only [c,Function.comp_apply,hi,hj,Sum.elim_inl,Sum.elim_inr,id_eq] using equal
        exact (hF (v,u) (pinCovered t j i v u hj hi) same.symm).elim
      | inr v =>
        apply congrArg Sum.inr
        simpa only [c,Function.comp_apply,hi,hj,Sum.elim_inr,id_eq] using equal
  have localPay (t : Lift) :
      ∃ w : Fin (order t+1) → K, (∀ i, w i ≠ 0) ∧
        (∀ j<order t, ∑ i, w i*c t i^j = 1/((j+1 : ℕ) : K)) ∧
        (∑ i, w i*c t i^(order t)) ≠ 1/((order t+1 : ℕ) : K) :=
    exists_inverseIndex_affine_quadrature_on_box (c t) (cls t) (by simp)
      (weightBox t) (weightPay t)
  refine ⟨x,hx,hG,fun t => Classical.choose (localPay t),fun t => ?_⟩
  exact ⟨cls t,Classical.choose_spec (localPay t)⟩

end RKResearch.Certified.PaidClockWeightSchedule
