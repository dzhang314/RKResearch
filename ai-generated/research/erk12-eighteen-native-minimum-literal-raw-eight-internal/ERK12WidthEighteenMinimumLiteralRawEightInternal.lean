module
public import ERK12WidthEighteenMinimumEntireRawDonorRank
public import ERK12WidthEighteenMinimumLiteralAxisExactGrid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem last_raw_score_earliest_clock
    (six : (originalOffUnitSignedScores A b).card=6)
    (F : Finset K) (cap : F.card≤2) :
    ∃ t : Fin 18,b t≠0 ∧ nodes A t≠0 ∧ nodes A t∉F ∧
      ∀ j < t,b j≠0 → nodes A j≠0 → nodes A j∈F := by
  classical
  let L := Finset.univ.filter (fun t : Fin 18=>b t≠0 ∧ nodes A t≠0 ∧ nodes A t∉F)
  have nonempty : L.Nonempty := by
    by_contra none
    have subset : originalOffUnitSignedScores A b⊆insert 0 F := by
      intro x score
      change x∈(effectiveReflectedScores (reflectedClock A) b).image (fun a=>1-a) at score
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp score
      obtain ⟨_,mass⟩ := mem_effectiveReflectedScores.mp ha
      obtain ⟨i,atA,active⟩ := clockPool_live_witness mass
      have live := (mul_ne_zero_iff.mp active).2
      have clock : nodes A i=1-a := by
        rw [←atA]
        change nodes A i=1-(1-nodes A i)
        rw [sub_sub_cancel]
      rw [←clock]
      apply Finset.mem_insert.mpr
      by_cases atZero : nodes A i=0
      · exact Or.inl atZero
      · refine Or.inr ?_
        by_contra missing
        exact none ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,live,atZero,missing⟩⟩
    have bound := Finset.card_le_card subset
    have extra := Finset.card_insert_le (a:=0) (s:=F)
    omega
  let t := L.min' nonempty
  have hi := Finset.mem_filter.mp (L.min'_mem nonempty)
  refine ⟨t,hi.2.1,hi.2.2.1,hi.2.2.2,?_⟩
  intro j earlier live nonzero
  by_contra absent
  have hj : j∈L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,live,nonzero,absent⟩
  exact (not_le_of_gt earlier) (L.min'_le j hj)

private theorem actual_three_living_chronology_of_six_scores
    (six : (originalOffUnitSignedScores A b).card=6) :
    ∃ ix : Fin 3→Fin 18,EarlyThreeLivingDonorRows A b ix := by
  classical
  obtain ⟨i,ib,ic,_,iFirst⟩ := last_raw_score_earliest_clock six ∅ (by simp)
  obtain ⟨j,jb,jc,jNew,jFirst⟩ := last_raw_score_earliest_clock six {nodes A i} (by simp)
  obtain ⟨k,kb,kc,kNew,kFirst⟩ :=
    last_raw_score_earliest_clock six {nodes A i,nodes A j} (Finset.card_le_two)
  have ji : nodes A j≠nodes A i := fun eq=>jNew (Finset.mem_singleton.mpr eq)
  have ki : nodes A k≠nodes A i := fun eq=>kNew (Finset.mem_insert.mpr (Or.inl eq))
  have kj : nodes A k≠nodes A j :=
    fun eq=>kNew (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr eq)))
  have ij : i≤j := by
    by_contra! earlier
    have h := iFirst j earlier jb jc
    simp at h
  have jk : j≤k := by
    by_contra! earlier
    exact ki (Finset.mem_singleton.mp (jFirst k earlier kb kc))
  have ijLt : i<j := lt_of_le_of_ne ij (fun eq=>ji (congrArg (nodes A) eq.symm))
  have jkLt : j<k := lt_of_le_of_ne jk (fun eq=>kj (congrArg (nodes A) eq.symm))
  let ix (q : Fin 3) : Fin 18 := if q=0 then i else if q=1 then j else k
  refine ⟨ix,⟨?_,?_,?_,?_,?_⟩⟩
  · intro q
    fin_cases q
    · simpa [ix] using (ijLt.trans jkLt).le
    · simpa [ix] using jkLt.le
    · exact le_rfl
  · intro q
    fin_cases q
    · simpa [ix] using ib
    · simpa [ix] using jb
    · simpa [ix] using kb
  · intro q
    fin_cases q
    · simpa [ix] using ic
    · simpa [ix] using jc
    · simpa [ix] using kc
  · intro q r same
    have ij' : nodes A i≠nodes A j := Ne.symm ji
    have ik' : nodes A i≠nodes A k := Ne.symm ki
    have jk' : nodes A j≠nodes A k := Ne.symm kj
    fin_cases q <;> fin_cases r <;> first | rfl | norm_num [ix,ji,ki,kj,ij',ik',jk'] at same
  · intro q earlier live
    by_cases atZero : nodes A q=0
    · exact Or.inl atZero
    · refine Or.inr ?_
      have reads := kFirst q (by simpa [ix] using earlier) live atZero
      simpa [ix,Finset.mem_insert,Finset.mem_singleton] using reads

variable [CharZero K]

/-- Original entirely raw literal-axis tableaux need at least eight
internal physical zeros. This excludes seven internal zeros in
this branch. It does not exclude eight or more, or assert the
same lift for a chart without the actual six-score binding. -/
theorem actual_minimum_literal_entire_raw_at_least_eight_internal
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    8≤((physicalZeroSites b).erase 0).card := by
  have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
  obtain ⟨ix,E⟩ := actual_three_living_chronology_of_six_scores grid.1
  exact actual_entirely_raw_three_living_donor_rank_floor strict ho raw (ix:=ix) E

#print axioms actual_minimum_literal_entire_raw_at_least_eight_internal

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
