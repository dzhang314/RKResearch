module
public import ERK12WidthEighteenRawExactEightFirstSix
public import ERK12WidthEighteenMinimumEntireRawOffAxisEight
public import ERK12WidthEighteenSharpRemainingRanks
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

variable [CharZero K]

omit [CharZero K] in
private theorem wholly_raw_gives_no_living_spill (raw : zeroSpace A 6≤ghostSpace b) :
    NoLivingSpill A b := by
  intro v pv
  refine ⟨0,(zeroSpace A 5).zero_mem,0,(zeroSpace A 5).zero_mem,?_⟩
  have z : diag b v=0 := LinearMap.mem_ker.mp (raw pv)
  rw [z,map_zero,add_zero,map_zero]

/-- In the entire-raw original exact-eight chart the first nonzero
living abscissa has at least seven earlier nonorigin zero weights.
The next two new physical clocks and the required pure ranks follow
from ordinary order and wholly rawness, not from an extra choice of
axis or first adjoint. No numerical ordering of the field is used. -/
theorem actual_entirely_raw_eight_first_living_has_seven_raw
    (strict : ∀ l m,l≤m → A l m=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {i : Fin 18} (bi : b i≠0) (cx : nodes A i≠0)
    (first : ∀ l < i,b l≠0 → nodes A l=0) :
    7≤(originalInternalRawBefore b i).card := by
  classical
  have clean (l : Fin 18) (live : b l≠0) (v : Fin 18→K) (pv : v∈zeroSpace A 6) : v l=0 :=
    (mul_eq_zero.mp (mem_ghostSpace.mp (raw pv) l)).resolve_left live
  have bound := clean_first_living_nonzero_raw_prefix_floor strict clean bi cx first
  have e : erkUniformFloor 6=7 := by
    have h := congrArg (fun xs : List ℕ=>xs[6]?) erkUniformFloor_through_twenty
    change some (erkUniformFloor 6)=some 7 at h
    exact Option.some.inj h
  rw [e] at bound
  by_contra! few
  have six : (originalInternalRawBefore b i).card=6 := by omega
  have scores := actual_original_six_nonunit_signed_score_floor ho
  obtain ⟨j,bj,cy,jNew,jFirst⟩ :=
    earliest_nonzero_live_outside scores {nodes A i} (by simp)
  have yx : nodes A j≠nodes A i := fun h=>jNew (Finset.mem_singleton.mpr h)
  have ijle : i≤j := by
    by_contra! earlier
    exact cy (first j earlier bj)
  have ij : i < j := lt_of_le_of_ne ijle
    (fun same=>yx (congrArg (nodes A) same.symm))
  have second (l : Fin 18) (lj : l < j) (bl : b l≠0) :
      nodes A l=0 ∨ nodes A l=nodes A i := by
    by_cases zero : nodes A l=0
    · exact Or.inl zero
    · exact Or.inr (Finset.mem_singleton.mp (jFirst l lj bl zero))
  obtain ⟨k,bk,cz,kNew,kFirst⟩ :=
    earliest_nonzero_live_outside scores {nodes A i,nodes A j} Finset.card_le_two
  have zx : nodes A k≠nodes A i := fun h=>kNew (Finset.mem_insert.mpr (Or.inl h))
  have zy : nodes A k≠nodes A j :=
    fun h=>kNew (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have jkle : j≤k := by
    by_contra! earlier
    exact zx (Finset.mem_singleton.mp (jFirst k earlier bk cz))
  have jk : j < k := lt_of_le_of_ne jkle
    (fun same=>zy (congrArg (nodes A) same.symm))
  have third (l : Fin 18) (lk : l < k) (bl : b l≠0) :
      nodes A l=0 ∨ nodes A l=nodes A i ∨ nodes A l=nodes A j := by
    by_cases zero : nodes A l=0
    · exact Or.inl zero
    · refine Or.inr ?_
      simpa only [Finset.mem_insert,Finset.mem_singleton] using kFirst l lk bl zero
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have no := wholly_raw_gives_no_living_spill raw
  have f6 : WidthPureRank A 6≤6 := by
    rcases (actual_width_eighteen_frame strict ho).pure_pairs with low|high|top
    · exact low.2.le
    · exact ((actual_width18_sharp_requires_spill_and_live_peers strict ho high.2).1 no).elim
    · exact ((actual_width18_sharp_requires_spill_and_live_peers strict ho top.2).1 no).elim
  exact actual_entirely_raw_eight_first_six_chronological_false strict ho f5 f6 raw eight
    ij jk bi bj bk cx cy cz yx zx zy first second third six

#print axioms actual_entirely_raw_eight_first_living_has_seven_raw

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
