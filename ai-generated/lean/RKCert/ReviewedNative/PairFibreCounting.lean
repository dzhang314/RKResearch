module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Multiset.Filter

@[expose] public section

namespace RKResearch.Certified
open Polynomial
open scoped Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]

/-- At a fixed clock, different pairs have different second coordinates.
A nonzero univariate equation in the second coordinate hence bounds
the fibre cardinality by its degree. -/
theorem pair_fibre_card_le_natDegree
    (S : Finset (R×R)) (x : R) (p : R[X]) (nonzero : p≠0)
    (root : ∀ v∈S, x=v.1 → p.IsRoot v.2) :
    (S.filter (fun v => x=v.1)).card≤p.natDegree := by
  let T := S.filter (fun v => x=v.1)
  have maps : (T : Set (R×R)).MapsTo Prod.snd p.roots.toFinset := by
    intro v hv
    have h := Finset.mem_filter.mp (show v∈T from hv)
    exact Multiset.mem_toFinset.mpr ((mem_roots nonzero).mpr (root v h.1 h.2))
  have inj : (T : Set (R×R)).InjOn Prod.snd := by
    intro v hv w hw e
    have v₁ := (Finset.mem_filter.mp (show v∈T from hv)).2
    have w₁ := (Finset.mem_filter.mp (show w∈T from hw)).2
    exact Prod.ext (v₁.symm.trans w₁) e
  exact (Finset.card_le_card_of_injOn Prod.snd maps inj).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' p))

/-- A projection with at most two pairs per clock is paid by its roots
if two distinct defects at the same clock give a double root. This
abstract payment applies equally to affine and quadratic incidence. -/
theorem pair_clock_multiset_le_roots
    (S : Finset (R×R)) (p : R[X]) (nonzero : p≠0)
    (fibre : ∀ x, (S.filter (fun v => x=v.1)).card≤2)
    (root : ∀ v∈S, p.IsRoot v.1)
    (double : ∀ v∈S, ∀ w∈S, v.1=w.1 → v.2≠w.2 → 2≤rootMultiplicity v.1 p) :
    S.val.map Prod.fst≤p.roots := by
  apply Multiset.le_iff_count.mpr
  intro x
  rw [Multiset.count_map, Polynomial.count_roots, ←Finset.filter_val, ←Finset.card_def]
  let T := S.filter (fun v => x=v.1)
  change T.card≤rootMultiplicity x p
  by_cases two : 1<T.card
  · obtain ⟨v,hv,w,hw,ne⟩ := Finset.one_lt_card.mp two
    obtain ⟨vS,vx⟩ := Finset.mem_filter.mp (show v∈T from hv)
    obtain ⟨wS,wx⟩ := Finset.mem_filter.mp (show w∈T from hw)
    have hclock := vx.symm.trans wx
    have hdef : v.2≠w.2 := fun e => ne (Prod.ext hclock e)
    have h := double v vS w wS hclock hdef
    rw [←vx] at h
    exact (fibre x).trans h
  · by_cases empty : T.card=0
    · simp [empty]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨vS,vx⟩ := Finset.mem_filter.mp (show v∈T from hv)
    have h := (rootMultiplicity_pos nonzero).mpr (root v vS)
    rw [←vx] at h
    omega

omit [DecidableEq R] in
/-- Exact cardinality saturation leaves no spare root multiplicity.
No analysis of unobserved field points or splitting is required. -/
theorem pair_clock_multiset_eq_roots_of_degree_cap
    (S : Finset (R×R)) (p : R[X])
    (projection : S.val.map Prod.fst≤p.roots) (degree : p.natDegree≤S.card) :
    S.val.map Prod.fst=p.roots := by
  apply Multiset.eq_of_le_of_card_le projection
  rw [Multiset.card_map, ←Finset.card_def]
  exact (card_roots' p).trans degree

end RKResearch.Certified
