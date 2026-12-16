module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

@[expose] public section

/-! # Persistent clock labels charged only at the leading coordinate -/

namespace RKResearch.Certified.SampleClockGateSelection

open MvPolynomial Finsupp MonomialOrder
open scoped MonomialOrder

variable {σ ρ K : Type*} [LinearOrder σ] [WellFoundedGT σ]
    [Fintype ρ] [CommRing K] [IsDomain K]

/-- Put younger labels earlier in the chosen variable order and orient
each required unordered pair with its younger label first. The pair
then charges only that label in the full-degree leading monomial. -/
noncomputable def youngerClockLoad (gates : ρ → MvPolynomial σ K)
    (pairs : Finset (σ × σ)) (pins : Finset (σ × K)) (i : σ) : ℕ :=
  (∑ t : ρ, (degLex.degree (gates t)) i) +
    (pairs.filter fun u => u.1=i).card + (pins.filter fun u => u.1=i).card

omit [WellFoundedGT σ] in
private theorem sum_single_charge {T : Type*} (s : Finset T) (loc : T → σ) (i : σ) :
    ((∑ u ∈ s, Finsupp.single (loc u) 1 : σ →₀ ℕ) i) =
      (s.filter fun u => loc u=i).card := by
  let atI : (σ →₀ ℕ) →+ ℕ := Finsupp.applyAddHom i
  change atI _ = _
  rw [map_sum]
  simp only [atI,Finsupp.applyAddHom_apply,Finsupp.single_apply]
  rw [← Finset.sum_filter]
  simp

-- The name of the same coefficient theorem changed between the pins.
-- Each compiler intentionally takes just one alternative.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
omit [LinearOrder σ] [WellFoundedGT σ] in
private theorem coeff_grid_exists [Finite σ] (P : MvPolynomial σ K) (d : σ →₀ ℕ)
    (live : P.coeff d ≠ 0) (full : P.totalDegree = d.degree)
    (box : σ → Finset K) (pay : ∀ i, d i < (box i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ box i) ∧ eval x P ≠ 0 := by
  first
  | exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero P d live full box pay
  | exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero P d live full box pay

/-- One tuple pays all supplied polynomial gates and the exact finite
pair/pin inventories. Unlike the separate degree selector, each pair
is charged only to its first (higher-priority, younger) coordinate. -/
theorem exists_clock_choices_by_younger_charge [Finite σ]
    (gates : ρ → MvPolynomial σ K) (live : ∀ t, gates t ≠ 0)
    (pairs : Finset (σ × σ)) (oriented : ∀ u ∈ pairs, u.1 < u.2)
    (pins : Finset (σ × K)) (box : σ → Finset K)
    (pay : ∀ i, youngerClockLoad gates pairs pins i < (box i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ box i) ∧ (∀ t, eval x (gates t) ≠ 0) ∧
      (∀ u ∈ pairs, x u.1 ≠ x u.2) ∧ (∀ u ∈ pins, x u.1 ≠ u.2) := by
  classical
  let f := fun u : σ × σ => (X u.1-X u.2 : MvPolynomial σ K)
  let g := fun u : σ × K => (X u.1-C u.2 : MvPolynomial σ K)
  let P := (∏ t : ρ, gates t) * (∏ u ∈ pairs, f u) * (∏ u ∈ pins, g u)
  have df (u : σ × σ) (mem : u ∈ pairs) :
      degLex.degree (f u) = Finsupp.single u.1 1 := by
    unfold f
    rw [degree_sub_of_lt,degree_X]
    rw [degree_X,degree_X]
    exact degLex_single_lt_iff.mpr (oriented u mem)
  have dg (u : σ × K) : degLex.degree (g u) = Finsupp.single u.1 1 :=
    degree_X_sub_C degLex u.1 u.2
  have fLive (u : σ × σ) (mem : u ∈ pairs) : f u ≠ 0 := by
    intro dead
    have h := df u mem
    simp [dead] at h
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) h.symm
  have gLive (u : σ × K) : g u ≠ 0 := by
    intro dead
    have h := dg u
    simp [dead] at h
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) h.symm
  have l₀ : (∏ t : ρ, gates t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => live t
  have l₁ : (∏ u ∈ pairs, f u) ≠ 0 := Finset.prod_ne_zero_iff.mpr fLive
  have l₂ : (∏ u ∈ pins, g u) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => gLive u
  have nz : P ≠ 0 := mul_ne_zero (mul_ne_zero l₀ l₁) l₂
  have exp :
      degLex.degree P = (∑ t : ρ, degLex.degree (gates t)) +
        (∑ u ∈ pairs, Finsupp.single u.1 1) + (∑ u ∈ pins, Finsupp.single u.1 1) := by
    unfold P
    rw [degree_mul (mul_ne_zero l₀ l₁) l₂,degree_mul l₀ l₁,
      degree_prod (fun t _ => live t),degree_prod fLive,degree_prod (fun u _ => gLive u)]
    rw [Finset.sum_congr rfl df, Finset.sum_congr rfl (fun u _ => dg u)]
  have chosen (i : σ) : (degLex.degree P) i < (box i).card := by
    rw [exp,Finsupp.add_apply,Finsupp.add_apply,sum_single_charge,sum_single_charge]
    have h := pay i
    unfold youngerClockLoad at h
    simpa only [Finsupp.finsetSum_apply] using h
  obtain ⟨x,hx,hp⟩ := coeff_grid_exists P (degLex.degree P)
    (degLex.leadingCoeff_ne_zero_iff.mpr nz) degree_degLexDegree.symm box chosen
  simp only [P,map_mul,map_prod] at hp
  obtain ⟨⟨hG,hP⟩,hF⟩ := (mul_ne_zero_iff.mp hp).imp_left mul_ne_zero_iff.mp
  refine ⟨x,hx,fun t => Finset.prod_ne_zero_iff.mp hG t (Finset.mem_univ t),?_,?_⟩
  · intro u hu
    simpa only [f,map_sub,eval_X,sub_ne_zero] using Finset.prod_ne_zero_iff.mp hP u hu
  · intro u hu
    simpa only [g,map_sub,eval_X,eval_C,sub_ne_zero] using Finset.prod_ne_zero_iff.mp hF u hu

end RKResearch.Certified.SampleClockGateSelection
