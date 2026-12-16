module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-! # Simultaneous scalar gates on clock boxes

Distinctness and fixed-site exclusions contribute only to the
coordinates they actually touch. The same box argument works over
unordered fields; the rational specialization supplies negative clocks.
-/

namespace RKResearch.Certified.SampleClockGates

open MvPolynomial

variable {σ ρ K : Type*} [CommRing K] [IsDomain K]

private theorem exists_eval_ne_zero_on_box [Finite σ]
    (P : MvPolynomial σ K) (live : P ≠ 0) (box : σ → Finset K)
    (pay : ∀ i, P.degreeOf i < (box i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ box i) ∧ eval x P ≠ 0 := by
  by_contra! no
  exact live (eq_zero_of_eval_zero_at_prod_finset P box pay no)

private theorem pair_ne_zero (i j : σ) (ne : i ≠ j) :
    (X i-X j : MvPolynomial σ K) ≠ 0 := by
  classical
  intro z
  have h := congrArg (eval (fun k : σ => if k=i then (1 : K) else 0)) z
  simp [ne.symm] at h

private theorem site_ne_zero (i : σ) (s : K) : (X i-C s : MvPolynomial σ K) ≠ 0 := by
  intro z
  have h := congrArg (eval (fun _ : σ => s+1)) z
  simp at h

variable [Fintype ρ] [DecidableEq σ]

/-- Separate-degree charge of a clock: supplied polynomial gates,
required pair differences touching it, and its own forbidden sites.
Pairs may be any finite inventory, not just all pairs. -/
noncomputable def clockLoad (gates : ρ → MvPolynomial σ K)
    (pairs : Finset (σ × σ)) (forbidden : Finset (σ × K)) (i : σ) : ℕ :=
  (∑ s : ρ, (gates s).degreeOf i) +
    (pairs.filter fun p => i=p.1 ∨ i=p.2).card +
    (forbidden.filter fun p => i=p.1).card

private theorem pair_degree (i : σ) (p : σ × σ) :
    (X p.1-X p.2 : MvPolynomial σ K).degreeOf i ≤ if i=p.1 ∨ i=p.2 then 1 else 0 := by
  refine (degreeOf_sub_le i _ _).trans ?_
  simp only [degreeOf_X]
  by_cases h : i=p.1 ∨ i=p.2
  · simp only [h, ite_true]
    exact max_le (by split <;> decide) (by split <;> decide)
  · have h' := not_or.mp h
    simp [h'.1,h'.2]

private theorem site_degree (i : σ) (p : σ × K) :
    (X p.1-C p.2 : MvPolynomial σ K).degreeOf i ≤ if i=p.1 then 1 else 0 := by
  exact (degreeOf_sub_le i _ _).trans (by simp [degreeOf_X])

omit [IsDomain K] [DecidableEq σ] in
private theorem degree_product_of_charged {τ : Type*}
    (i : σ) (T : Finset τ) (f : τ → MvPolynomial σ K) (s : τ → Prop) [DecidablePred s]
    (bound : ∀ j ∈ T, (f j).degreeOf i ≤ if s j then 1 else 0) :
    (∏ j ∈ T, f j).degreeOf i ≤ (T.filter s).card := by
  calc
    _ ≤ ∑ j ∈ T, (f j).degreeOf i := degreeOf_prod_le _ _ _
    _ ≤ ∑ j ∈ T, if s j then 1 else 0 := Finset.sum_le_sum bound
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- All scalar gates can be paid simultaneously when each coordinate
has more choices than its own separate-degree budget. The caller can
use a shared grid or independent allowable sets for different labels. -/
theorem exists_clock_choices_on_box [Finite σ]
    (gates : ρ → MvPolynomial σ K) (live : ∀ s, gates s ≠ 0)
    (pairs : Finset (σ × σ)) (noSelf : ∀ p ∈ pairs, p.1 ≠ p.2)
    (forbidden : Finset (σ × K)) (box : σ → Finset K)
    (pay : ∀ i, clockLoad gates pairs forbidden i < (box i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ box i) ∧ (∀ s, eval x (gates s) ≠ 0) ∧
      (∀ p ∈ pairs, x p.1 ≠ x p.2) ∧ (∀ p ∈ forbidden, x p.1 ≠ p.2) := by
  classical
  let f := fun p : σ × σ => (X p.1-X p.2 : MvPolynomial σ K)
  let g := fun p : σ × K => (X p.1-C p.2 : MvPolynomial σ K)
  let P := (∏ s : ρ, gates s) * (∏ p ∈ pairs, f p) * (∏ p ∈ forbidden, g p)
  have nz : P ≠ 0 := mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => live i)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pair_ne_zero p.1 p.2 (noSelf p hp)))
    (Finset.prod_ne_zero_iff.mpr fun p _ => site_ne_zero p.1 p.2)
  have deg (i : σ) : P.degreeOf i ≤ clockLoad gates pairs forbidden i := by
    unfold P clockLoad
    calc
      _ ≤ ((∏ s : ρ, gates s) * (∏ p ∈ pairs, f p)).degreeOf i +
            (∏ p ∈ forbidden, g p).degreeOf i := degreeOf_mul_le _ _ _
      _ ≤ ((∏ s : ρ, gates s).degreeOf i + (∏ p ∈ pairs, f p).degreeOf i) +
            (∏ p ∈ forbidden, g p).degreeOf i := Nat.add_le_add_right (degreeOf_mul_le _ _ _) _
      _ ≤ _ := Nat.add_le_add
        (Nat.add_le_add (degreeOf_prod_le _ _ _)
          (degree_product_of_charged i pairs f _ fun p _ => pair_degree i p))
        (degree_product_of_charged i forbidden g _ fun p _ => site_degree i p)
  obtain ⟨x, hx, hp⟩ := exists_eval_ne_zero_on_box P nz box (fun i => (deg i).trans_lt (pay i))
  simp only [P, map_mul, map_prod] at hp
  obtain ⟨⟨hgates,hpairs⟩,hsites⟩ := (mul_ne_zero_iff.mp hp).imp_left mul_ne_zero_iff.mp
  refine ⟨x,hx,fun s => Finset.prod_ne_zero_iff.mp hgates s (Finset.mem_univ s), ?_, ?_⟩
  · intro p h
    have z := Finset.prod_ne_zero_iff.mp hpairs p h
    simpa only [f,map_sub,eval_X,sub_ne_zero] using z
  · intro p h
    have z := Finset.prod_ne_zero_iff.mp hsites p h
    simpa only [g,map_sub,eval_X,eval_C,sub_ne_zero] using z

/-- The entire finite coefficient field is an admissible box if its
size exceeds every separate degree charge. -/
theorem exists_clock_choices_of_card [Finite σ] [Fintype K]
    (gates : ρ → MvPolynomial σ K) (live : ∀ s, gates s ≠ 0)
    (pairs : Finset (σ × σ)) (noSelf : ∀ p ∈ pairs, p.1 ≠ p.2)
    (forbidden : Finset (σ × K)) (pay : ∀ i, clockLoad gates pairs forbidden i < Fintype.card K) :
    ∃ x : σ → K, (∀ s, eval x (gates s) ≠ 0) ∧ (∀ p ∈ pairs, x p.1 ≠ x p.2) ∧
      (∀ p ∈ forbidden, x p.1 ≠ p.2) := by
  obtain ⟨x,_,hg,hp,hf⟩ := exists_clock_choices_on_box gates live pairs noSelf forbidden
    (fun _ => Finset.univ) (fun i => by simpa only [Finset.card_univ] using pay i)
  exact ⟨x,hg,hp,hf⟩

/-- The first N negative integers, regarded as distinct rational clocks. -/
def negativeGrid (N : ℕ) : Finset ℚ :=
  (Finset.range N).image fun i => -((i+1 : ℕ) : ℚ)

theorem negativeGrid_card (N : ℕ) : (negativeGrid N).card = N := by
  rw [negativeGrid, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  exact Nat.succ.inj (Nat.cast_injective (R:=ℚ) (neg_injective h))

theorem negative_of_mem_grid {N : ℕ} {x : ℚ} (h : x ∈ negativeGrid N) : x < 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact neg_lt_zero.mpr (Nat.cast_pos.mpr (Nat.succ_pos i))

/-- Any finite family of nonzero rational gates can be avoided on
one finite negative integer grid while keeping all labels distinct
and avoiding any finite inventory of fixed clocks. -/
theorem exists_negative_rational_grid_avoiding [Fintype σ]
    (gates : ρ → MvPolynomial σ ℚ) (live : ∀ s, gates s ≠ 0) (fixed : Finset ℚ) :
    ∃ (N : ℕ) (x : σ → ℚ), (∀ i, x i ∈ negativeGrid N) ∧
      Function.Injective x ∧ (∀ i, x i ∉ fixed) ∧ (∀ s, eval x (gates s) ≠ 0) := by
  classical
  let pairs : Finset (σ × σ) := Finset.univ.filter fun p => p.1 ≠ p.2
  let forbidden : Finset (σ × ℚ) := Finset.univ.product fixed
  let D := Finset.univ.sup (clockLoad gates pairs forbidden)
  have pay (i : σ) : clockLoad gates pairs forbidden i < (negativeGrid (D+1)).card := by
    rw [negativeGrid_card]
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=clockLoad gates pairs forbidden) (Finset.mem_univ i))
  obtain ⟨x,hx,hg,hd,hf⟩ := exists_clock_choices_on_box gates live pairs
    (fun p h => (Finset.mem_filter.mp h).2) forbidden (fun _ => negativeGrid (D+1)) pay
  refine ⟨D+1,x,hx,?_,?_,hg⟩
  · intro i j eq
    by_contra ne
    exact (hd (i,j) (by simp [pairs,ne])) eq
  · intro i hi
    exact (hf (i,x i) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩)) rfl

end RKResearch.Certified.SampleClockGates
