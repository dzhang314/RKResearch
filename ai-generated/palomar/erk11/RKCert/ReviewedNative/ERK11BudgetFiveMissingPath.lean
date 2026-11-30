module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The one-omitted-row part of the budget-five penultimate tap

The path sums below retain all six physical suffix coordinates, including
contributions ending before the last row. No interchanging consecutive
stage clocks or deleting a row is part of the proof.
-/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open scoped BigOperators
variable {K : Type*} [Field K]

/-- Skip one physical position in an increasing five-position path. -/
def skipOne (h : Fin 6) (a : Fin 5) : Fin 6 :=
  ⟨if a.val < h.val then a.val else a.val+1, by split <;> omega⟩

def fourTerm (A : Fin 6 → Fin 6 → K) (β v : Fin 6 → K) (h : Fin 6) : K :=
  β (skipOne h 4) * A (skipOne h 4) (skipOne h 3) * A (skipOne h 3) (skipOne h 2) *
    A (skipOne h 2) (skipOne h 1) * A (skipOne h 1) (skipOne h 0) * v (skipOne h 0)

def topTerm (A : Fin 6 → Fin 6 → K) (β v : Fin 6 → K) : K :=
  β 5 * A 5 4 * A 4 3 * A 3 2 * A 2 1 * A 1 0 * v 0

def penultimate (A : Fin 6 → Fin 6 → K) (β v : Fin 6 → K) : K :=
  ∑ h : Fin 6, fourTerm A β v h

def clockedFour (A : Fin 6 → Fin 6 → K) (β v Y : Fin 6 → K) (a : Fin 5) : K :=
  ∑ h : Fin 6, Y (skipOne h a) * fourTerm A β v h

/-- The fifteen increasing three-edge paths, allowing every start and end. -/
def threePath : Fin 15 → Fin 4 → Fin 6 :=
  ![![0,1,2,3], ![0,1,2,4], ![0,1,2,5], ![0,1,3,4], ![0,1,3,5],
    ![0,1,4,5], ![0,2,3,4], ![0,2,3,5], ![0,2,4,5], ![0,3,4,5],
    ![1,2,3,4], ![1,2,3,5], ![1,2,4,5], ![1,3,4,5], ![2,3,4,5]]

def threeTerm (A : Fin 6 → Fin 6 → K) (β v : Fin 6 → K) (p : Fin 4 → Fin 6) : K :=
  β (p 3) * A (p 3) (p 2) * A (p 2) (p 1) * A (p 1) (p 0) * v (p 0)

def clockedThree (A : Fin 6 → Fin 6 → K) (β v Y : Fin 6 → K) (a : Fin 4) : K :=
  ∑ h : Fin 15, Y (threePath h a) * threeTerm A β v (threePath h)

private theorem edge_survives_ne_omissions : ∀ (e : Fin 5) (h : Fin 6),
    h ≠ e.castSucc → h ≠ e.succ → ∃ j : Fin 4,
      skipOne h j.castSucc = e.castSucc ∧ skipOne h j.succ = e.succ := by decide

private theorem common_ordinal : ∀ (e : Fin 5) (i : Fin 6),
    i ≠ e.castSucc → i ≠ e.succ → ∃ a : Fin 5,
      skipOne e.castSucc a = i ∧ skipOne e.succ a = i := by decide

private theorem omit_origin_ne_zero : ∀ h : Fin 6, h ≠ 0 → skipOne h 0 = 0 := by decide

private theorem omit_zero_succ : ∀ a : Fin 5, skipOne 0 a = a.succ := by decide

private theorem fourTerm_zero_on_missing (A : Fin 6 → Fin 6 → K) (β v : Fin 6 → K)
    (e : Fin 5) (dead : A e.succ e.castSucc = 0)
    (h : Fin 6) (h₀ : h ≠ e.castSucc) (h₁ : h ≠ e.succ) :
    fourTerm A β v h = 0 := by
  obtain ⟨j,hj,hk⟩ := edge_survives_ne_omissions e h h₀ h₁
  have cut : A (skipOne h j.succ) (skipOne h j.castSucc) = 0 := by rw [hj,hk,dead]
  fin_cases j
  · change A (skipOne h 1) (skipOne h 0)=0 at cut
    simp [fourTerm,cut]
  · change A (skipOne h 2) (skipOne h 1)=0 at cut
    simp [fourTerm,cut]
  · change A (skipOne h 3) (skipOne h 2)=0 at cut
    simp [fourTerm,cut]
  · change A (skipOne h 4) (skipOne h 3)=0 at cut
    simp [fourTerm,cut]

private theorem top_dead_edge (A : Fin 6 → Fin 6 → K) (β v : Fin 6 → K)
    (b5 : β 5 ≠ 0) (v0 : v 0 ≠ 0) (top : topTerm A β v = 0) :
    ∃ e : Fin 5, A e.succ e.castSucc = 0 := by
  by_contra h
  push Not at h
  have h0 : A 1 0 ≠ 0 := h 0
  have h1 : A 2 1 ≠ 0 := h 1
  have h2 : A 3 2 ≠ 0 := h 2
  have h3 : A 4 3 ≠ 0 := h 3
  have h4 : A 5 4 ≠ 0 := h 4
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero b5 h4) h3) h2) h1) h0) v0) top

private theorem sum_except_edge {f : Fin 6 → K} (e : Fin 5)
    (h : ∀ i, i ≠ e.castSucc → i ≠ e.succ → f i = 0) :
    ∑ i : Fin 6, f i = f e.castSucc + f e.succ := by
  classical
  have apart : e.castSucc ≠ e.succ := by
    intro z
    have k := congrArg Fin.val z
    simp at k
  let S : Finset (Fin 6) := {e.castSucc, e.succ}
  calc
    _ = ∑ i ∈ S, f i := (Finset.sum_subset (Finset.subset_univ _) (by
      intro j _ notin
      have both : j ≠ e.castSucc ∧ j ≠ e.succ := by simpa [S] using notin
      exact h j both.1 both.2)).symm
    _ = _ := by simp [S, apart]

private theorem three_leaks_missing (A : Fin 6 → Fin 6 → K) (β v Y : Fin 6 → K)
    (e : Fin 5) (dead : A e.succ e.castSucc = 0)
    (ends : ∀ i : Fin 6, i ≠ e.castSucc → i ≠ e.succ → Y i = 0) :
    ∃ a : Fin 4, clockedThree A β v Y a = 0 := by
  fin_cases e
  · refine ⟨2, ?_⟩
    have h2 := ends 2 (by decide) (by decide)
    have h3 := ends 3 (by decide) (by decide)
    have h4 := ends 4 (by decide) (by decide)
    simp [clockedThree, threePath, threeTerm, Fin.sum_univ_succ, h2,h3,h4]
  · refine ⟨3, ?_⟩
    have h3 := ends 3 (by decide) (by decide)
    have h4 := ends 4 (by decide) (by decide)
    have h5 := ends 5 (by decide) (by decide)
    simp [clockedThree, threePath, threeTerm, Fin.sum_univ_succ, h3,h4,h5]
  · refine ⟨0, ?_⟩
    have h0 := ends 0 (by decide) (by decide)
    have h1 := ends 1 (by decide) (by decide)
    have h32 : A 3 2 = 0 := dead
    simp [clockedThree, threePath, threeTerm, Fin.sum_univ_succ, h0,h1,h32]
  · refine ⟨0, ?_⟩
    have h0 := ends 0 (by decide) (by decide)
    have h1 := ends 1 (by decide) (by decide)
    have h2 := ends 2 (by decide) (by decide)
    simp [clockedThree, threePath, threeTerm, Fin.sum_univ_succ, h0,h1,h2]
  · refine ⟨0, ?_⟩
    have h0 := ends 0 (by decide) (by decide)
    have h1 := ends 1 (by decide) (by decide)
    have h2 := ends 2 (by decide) (by decide)
    simp [clockedThree, threePath, threeTerm, Fin.sum_univ_succ, h0,h1,h2]

/-- No top path at budget five implies no penultimate tap. `paid4` and
`paid3` are the actual one-clock word tests at respective costs 5 and 4.
The exceptional physical missing edge 2→3 is retained in the proof. -/
theorem penultimate_eq_zero_of_top_eq_zero (A : Fin 6 → Fin 6 → K) (β v Y : Fin 6 → K)
    (κ : Fin 4 → K) (last : β 5 ≠ 0) (top : topTerm A β v = 0)
    (paid4 : ∀ a : Fin 5, clockedFour A β v Y a = 0)
    (paid3 : ∀ a : Fin 4, clockedThree A β v Y a = κ a * penultimate A β v)
    (live : ∀ a, κ a ≠ 0) : penultimate A β v = 0 := by
  classical
  by_contra nt
  have contra (a : Fin 4) (zero : clockedThree A β v Y a = 0) : False :=
    (mul_ne_zero (live a) nt) ((paid3 a).symm.trans zero)
  by_cases v0 : v 0 = 0
  · have omit0 (h : Fin 6) (hne : h ≠ 0) : fourTerm A β v h = 0 := by
      simp [fourTerm, omit_origin_ne_zero h hne, v0]
    have alone : penultimate A β v = fourTerm A β v 0 := by
      apply Finset.sum_eq_single 0
      · exact fun h _ hne => omit0 h hne
      · simp
    have all (j : Fin 5) : Y j.succ = 0 := by
      have read : clockedFour A β v Y j = Y j.succ * fourTerm A β v 0 := by
        simp only [clockedFour, ←omit_zero_succ j]
        apply Finset.sum_eq_single 0
        · intro h _ hne; rw [omit0 h hne, mul_zero]
        · simp
      exact (mul_eq_zero.mp (read.symm.trans (paid4 j))).resolve_right (alone ▸ nt)
    have h1 : Y 1 = 0 := all 0
    have h2 : Y 2 = 0 := all 1
    have h3 : Y 3 = 0 := all 2
    apply contra 1
    simp [clockedThree,threePath,threeTerm,Fin.sum_univ_succ,h1,h2,h3]
  · obtain ⟨e,dead⟩ := top_dead_edge A β v last v0 top
    have edgeOnly := fourTerm_zero_on_missing A β v e dead
    have two : penultimate A β v = fourTerm A β v e.castSucc + fourTerm A β v e.succ :=
      sum_except_edge e edgeOnly
    have ends (i : Fin 6) (h₀ : i ≠ e.castSucc) (h₁ : i ≠ e.succ) : Y i = 0 := by
      obtain ⟨a, a₀,a₁⟩ := common_ordinal e i h₀ h₁
      have t := sum_except_edge (f := fun h => Y (skipOne h a) * fourTerm A β v h) e
        (fun h h₀ h₁ => by rw [edgeOnly h h₀ h₁,mul_zero])
      change clockedFour A β v Y a = _ at t
      rw [a₀,a₁, ←mul_add, ←two, paid4] at t
      exact (mul_eq_zero.mp t.symm).resolve_right nt
    obtain ⟨a,z⟩ := three_leaks_missing A β v Y e dead ends
    exact contra a z

end RKResearch.Certified.Graded.ERK11BudgetFive
