module
public import ERK12WidthEighteenMinimumEntireRawEightTiming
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

private theorem earliest_nonzero_live_outside
    (six : 6≤(originalOffUnitSignedScores A b).card)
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

/-- Choose the first three new nonzero living clock labels. The
chronological selection uses no fixed grid and does not count
duplicate times or duplicate apparent clock events. -/
theorem actual_three_living_chronology_of_signed_score_floor
    (six : 6≤(originalOffUnitSignedScores A b).card) :
    ∃ ix : Fin 3→Fin 18,EarlyThreeLivingDonorRows A b ix := by
  classical
  obtain ⟨i,ib,ic,_,iFirst⟩ := earliest_nonzero_live_outside six ∅ (by simp)
  obtain ⟨j,jb,jc,jNew,jFirst⟩ := earliest_nonzero_live_outside six {nodes A i} (by simp)
  obtain ⟨k,kb,kc,kNew,kFirst⟩ :=
    earliest_nonzero_live_outside six {nodes A i,nodes A j} (Finset.card_le_two)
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

/-- Original ordinary order twelve has at least six distinct
signed nonunit scores, regardless of terminal-axis membership.
Distinct clock values are preserved by undoing reflection. -/
theorem actual_original_six_nonunit_signed_score_floor (ho : HasOrder 12 A b) :
    6≤(originalOffUnitSignedScores A b).card := by
  classical
  change 6≤((effectiveReflectedScores (reflectedClock A) b).image (fun a=>1-a)).card
  have inj : Function.Injective (fun a : K=>1-a) := by
    intro a z eq
    simpa only [sub_sub_cancel] using congrArg (fun x : K=>1-x) eq
  rw [Finset.card_image_of_injective _ inj]
  exact actual_reflected_signed_scores ho

variable [CharZero K]

/-- The eight-internal-raw floor and its equality timing require
no actual terminal axis, alignment, or separate pure rank guard.
If the entire original F6 is raw, ordinary order pays the distinct
signed scores and the three true chronological readers. At exact
internal count eight all original raw rows are before reader three,
which has physical Fin index at least eleven. This does not
exclude count eight itself or the higher-count entirely raw cases. -/
theorem actual_entirely_raw_eight_with_third_living_timing
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) :
    8≤((physicalZeroSites b).erase 0).card ∧
      ∃ ix : Fin 3→Fin 18,EarlyThreeLivingDonorRows A b ix ∧
        (((physicalZeroSites b).erase 0).card=8 →
          (∀ p,b p=0 → p < ix 2) ∧ (11:ℕ) ≤ (ix 2).val) := by
  obtain ⟨ix,E⟩ := actual_three_living_chronology_of_signed_score_floor
    (actual_original_six_nonunit_signed_score_floor ho)
  refine ⟨actual_entirely_raw_three_living_donor_rank_floor strict ho raw E,ix,E,?_⟩
  intro eight
  exact ⟨actual_entirely_raw_eight_all_zeros_before_third strict ho raw E eight,
    actual_entirely_raw_eight_third_living_index_floor strict ho raw E eight⟩

#print axioms actual_three_living_chronology_of_signed_score_floor
#print axioms actual_original_six_nonunit_signed_score_floor
#print axioms actual_entirely_raw_eight_with_third_living_timing

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
