module

public import RKCert.ReviewedNative.GradedPathDistinctClockSites
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped BigOperators
variable {I R K : Type*} [Fintype I] [Zero R] {N : Matrix I I R} {b : I→R}

theorem two_rows_of_split (D : Profile N b 7) (c : I→K) {r : ℕ} (s : D.SplitClock c r) :
    2≤D.census r := by
  obtain ⟨i,j,ai,li,aj,lj,ne⟩:=s
  have pos:=D.pos_census r ⟨i,ai,li⟩
  by_contra! small
  obtain ⟨k,hk⟩:=D.one_census (show D.census r=1 by omega)
  exact ne (congrArg c ((hk.2.2 i ai li).trans (hk.2.2 j aj lj).symm))

def occupants (m e r : ℕ) : ℕ:=1+(if r=m then 1 else 0)+(if r=e then 1 else 0)

/-- The eight occupied heights consume eight rows; two different-clock
pairs consume the two remaining rows. No inactive row can be present. -/
theorem doubleton_budget (D : Profile N b 7) (c : I→K) (width : Fintype.card I≤10)
    (occ : ∀ r,r≤7 → ∃ i,D.active i ∧ D.level i=r) {m e : ℕ} (different : m≠e)
    (m8 : m<8) (e8 : e<8) (sm : D.SplitClock c m) (se : D.SplitClock c e) :
    Fintype.card I=10 ∧ (∀ i,D.active i) ∧ ∀ r,r<8 → D.census r=occupants m e r := by
  classical
  have lower (r : ℕ) (h : r∈Finset.range 8) : occupants m e r≤D.census r := by
    have positive:=D.pos_census r (occ r (by have z:=Finset.mem_range.mp h; omega))
    by_cases mm : r=m
    · subst r; simpa [occupants,different] using D.two_rows_of_split c sm
    · by_cases ee : r=e
      · subst r; simpa [occupants,mm] using D.two_rows_of_split c se
      · simpa [occupants,mm,ee] using positive
  have expense : ∑ r∈Finset.range 8,occupants m e r=10 := by
    simp [occupants,Finset.sum_add_distrib,m8,e8]
  have lo := Finset.sum_le_sum lower
  have top:=D.sum_census 8
  have exactSum : ∑ r∈Finset.range 8,D.census r=10 := by omega
  have exactWidth : Fintype.card I=10 := by omega
  have tight (r : ℕ) (h : r∈Finset.range 8) : D.census r=occupants m e r := by
    by_contra bad
    have z:=Finset.sum_lt_sum lower ⟨r,h,lt_of_le_of_ne (lower r h) (Ne.symm bad)⟩
    omega
  let act:=Finset.univ.filter D.active
  have u (r : ℕ) : D.fiber r=act.filter (fun i=>D.level i=r) := by ext i;simp [fiber,act]
  have actTop : (∑ r∈Finset.range 8,D.census r)≤act.card := by
    simp only [census,u]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_filter_le _ _
  have au : act=Finset.univ := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
  refine ⟨exactWidth,?_,fun r h=>tight r (Finset.mem_range.mpr h)⟩
  intro i
  have hi : i∈act := by rw [au]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp hi).2

end RKResearch.Certified.GradedPathHeight.Profile
