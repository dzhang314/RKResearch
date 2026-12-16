module

public import RKCert.ReviewedNative.LeadingClockGateSelection
public import RKCert.ReviewedNative.PaidSampleGramGate
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The exact leading charge of a paid mixed Gram gate -/

namespace RKResearch.Certified.ParametricNodalMoments

open MvPolynomial Finsupp MonomialOrder SampleClockGateSelection
open scoped MonomialOrder Polynomial

variable {σ K : Type*} [LinearOrder σ] [WellFoundedGT σ] [Field K]

private theorem degree_eq_of_top_coeff {G : MvPolynomial σ K} {e : σ →₀ ℕ}
    (live : G.coeff e ≠ 0) (cap : ∀ i, G.degreeOf i ≤ e i) :
    degLex.degree G = e := by
  have ne : G ≠ 0 := by rintro rfl; exact live (by simp)
  apply degLex.toSyn.injective
  refine le_antisymm (degLex.toSyn_monotone ?_) (degLex.le_degree (MvPolynomial.mem_support_iff.mpr live))
  intro i
  exact (monomial_le_degreeOf i (degLex.degree_mem_support ne)).trans (cap i)

/-- The paid mixed determinant attains all its sampled coordinate
caps in one full-degree monomial. This reuses the actual Gram
definition and shows the leading coefficient comes from the ordinary
Hilbert matrix, not from a joint clock-evaluation premise. -/
theorem degree_paid_sampleGramGate (S : Finset σ) (r : ℕ) {p : ℕ}
    (within : S.card+2*r+1 ≤ p) (paid : (p.factorial : K) ≠ 0) :
    degLex.degree (sampleGramGate (K:=K) S r) = (r+1) • squarefreeExponent S := by
  classical
  let e := squarefreeExponent S
  let Q := sampleGramPoly (K:=K) S r
  let H : Matrix (Fin (r+1)) (Fin (r+1)) K :=
    fun i j => 1/((i.val+j.val+1 : ℕ) : K)
  let s : K := (-1)^S.card
  let J : Matrix (Fin (r+1)) (Fin (r+1)) K := s • H
  have eAt (i : σ) : e i = if i∈S then 1 else 0 := by
    by_cases h : i∈S <;> simp [e,squarefreeExponent,h]
  have sLive : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have den (m : ℕ) (pos : 0<m) (bound : m ≤ p) : (m : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid pos bound
  have coeff (i j : Fin (r+1)) : (Q i j).coeff e = J i j := by
    change (hullMoment inverseIndexMass (Polynomial.X^(i.val+j.val)) S).coeff
      (squarefreeExponent S) = J i j
    rw [hullMoment_coeff _ _ _ _ (by rfl)]
    change (-1 : K)^S.card * inverseIndexMass (Polynomial.X^(i.val+j.val)*Polynomial.X^(S.card-S.card)) =
      s * H i j
    simp [H,s,inverseIndexMass_X_pow]
  have entryDegree (i j : Fin (r+1)) : degLex.degree (Q i j) = e := by
    apply degree_eq_of_top_coeff
    · rw [coeff]
      have hi := i.isLt
      have hj := j.isLt
      exact mul_ne_zero sLive (one_div_ne_zero (den _ (by omega) (by omega)))
    · intro u
      rw [eAt]
      exact hullMoment_degree_charge inverseIndexMass _ S u
  have JL (i j : Fin (r+1)) : degLex.leadingCoeff (Q i j) = J i j := by
    unfold MonomialOrder.leadingCoeff
    rw [entryDegree,coeff]
  have equivCoeff (π : Equiv.Perm (Fin (r+1))) :
      (∏ i, Q (π i) i).coeff ((r+1) • e) = ∏ i, J (π i) i := by
    simpa only [entryDegree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,JL] using
      degLex.coeff_prod_sum_degree (fun i => Q (π i) i) Finset.univ
  have detCoeff : (sampleGramGate (K:=K) S r).coeff ((r+1) • e) = J.det := by
    unfold sampleGramGate
    change Q.det.coeff ((r+1) • e) = J.det
    rw [Matrix.det_apply',Matrix.det_apply',MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro π _
    have sign : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ K) =
        C ((Equiv.Perm.sign π : ℤ) : K) := by simp
    rw [sign,MvPolynomial.coeff_C_mul,equivCoeff]
  have hi : Function.Injective H.mulVec := (injective_iff_map_eq_zero H.mulVecLin).mpr <| by
    intro v hz
    apply paid_shiftedHilbert_kernel (r:=r) (m:=p) 1 (by decide) (by omega) den
    intro i
    have h : (∑ j : Fin (r+1), H i j * v j) = 0 := congrFun hz i
    simpa only [H,one_div,one_mul,div_eq_mul_inv,mul_comm] using h
  have detH : H.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det H).mp (Matrix.mulVec_injective_iff_isUnit.mp hi))
  have detJ : J.det ≠ 0 := by
    rw [show J = s • H from rfl,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ sLive) detH
  apply degree_eq_of_top_coeff
  · rwa [detCoeff]
  · intro u
    change (sampleGramGate (K:=K) S r).degreeOf u ≤ ((r+1) • e) u
    rw [Finsupp.nsmul_apply,eAt]
    by_cases h : u∈S
    · simpa [h] using sampleGramGate_degree_charge (K:=K) S r u
    · simpa [h] using sampleGramGate_degree_charge (K:=K) S r u

/-- The exact persistent-label budget for the scheduled mixed banks.
The fixed finite pair inventory has the younger label first, and the
pins and pair constraints need not be the complete graph. -/
theorem exists_paidGram_clocks_by_younger_charge [Finite σ]
    {τ : Type*} [Fintype τ] (bank : τ → Finset σ) (r : τ → ℕ) {p : ℕ}
    (within : ∀ t, (bank t).card+2*r t+1 ≤ p) (paid : (p.factorial : K) ≠ 0)
    (pairs : Finset (σ × σ)) (oriented : ∀ u ∈ pairs, u.1<u.2)
    (pins : Finset (σ × K)) (box : σ → Finset K)
    (pay : ∀ i, (∑ t : τ, if i∈bank t then r t+1 else 0) +
      (pairs.filter fun u => u.1=i).card+(pins.filter fun u => u.1=i).card < (box i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ box i) ∧
      (∀ t, MvPolynomial.eval x (sampleGramGate (bank t) (r t)) ≠ 0) ∧
      (∀ u ∈ pairs, x u.1 ≠ x u.2) ∧ (∀ u ∈ pins, x u.1 ≠ u.2) := by
  let G := fun t : τ => sampleGramGate (K:=K) (bank t) (r t)
  apply exists_clock_choices_by_younger_charge G
    (fun t => sampleGramGate_ne_zero (bank t) (r t) (within t) paid) pairs oriented pins box
  intro i
  unfold youngerClockLoad
  have charge (t : τ) : (degLex.degree (G t)) i = if i∈bank t then r t+1 else 0 := by
    rw [show G t = sampleGramGate (bank t) (r t) from rfl,
      degree_paid_sampleGramGate _ _ (within t) paid,Finsupp.nsmul_apply]
    by_cases h : i∈bank t <;> simp [h,squarefreeExponent]
  simpa only [charge] using pay i

end RKResearch.Certified.ParametricNodalMoments
