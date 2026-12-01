module
public import ERKCleanReceiverTrackedRawPrefix
public import ERKCleanCubicMarkerDoubleAdvance
public import ERK12WidthEighteenRawExactEightFirstFloor

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse Module ERK12.WidthEighteen
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {s p : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- From a specified true terminal basis coordinate of the normalized
order-six prefix, the original second distinct living clock forces
two intervening raw positions. An unproved axis is never inferred. -/
theorem clean_tracked_cubic_axis_requires_two_raw_before_second
    (strict : ∀ l m,l≤m → A l m=0) (ho : HasOrder p A b) (pay : 4≤p)
    (clean : ∀ l,b l≠0 → ∀ w∈zeroSpace A 6,w l=0)
    {i j : Fin (s+1)} (ij : i < j)
    (bi : b i≠0) (bj : b j≠0)
    (cx : nodes A i≠0) (cy : nodes A j≠0) (yx : nodes A j≠nodes A i)
    (first : ∀ l < i,b l≠0 → nodes A l=0)
    (second : ∀ l < j,b l≠0 → nodes A l=0 ∨ nodes A l=nodes A i)
    {m : ℕ} (R : TrackedRawPrefixRepresentatives b i m) {t : Fin (m+1)}
    (last : LastActive (trackedRawOrderSixWeight A i R) t)
    (axis : coordinate (K:=K) t∈treeSpace (trackedRawOrderSixMatrix A i R) 3) :
    ∃ u v : Fin (s+1),i < u ∧ u < v ∧ v < j ∧ b u=0 ∧ b v=0 := by
  obtain ⟨r,r0,ri,_,clock,tap,g,pg,loc⟩ :=
    clean_tracked_last_active_cubic_axis_lifts strict clean bi cx first R last axis
  exact clean_localized_grade_three_requires_two_raw_before_second strict ho pay clean
    ri r0 clock tap ij bi bj cx cy yx second pg loc

omit [CharZero K] in
theorem two_later_raw_increase_total_internal_count {i u v : Fin (s+1)}
    (iu : i < u) (uv : u < v) (bu : b u=0) (bv : b v=0) :
    (originalInternalRawBefore b i).card+2≤((physicalZeroSites b).erase 0).card := by
  classical
  let S := originalInternalRawBefore b i
  let Z := (physicalZeroSites b).erase 0
  have members (l : Fin (s+1)) : l∈S ↔ l≠0 ∧ l < i ∧ b l=0 := by
    simp [S,originalInternalRawBefore]
  have u0 : u≠0 := ne_of_gt ((Fin.zero_le i).trans_lt iu)
  have v0 : v≠0 := ne_of_gt ((Fin.zero_le u).trans_lt uv)
  have du : u∉insert v S := by
    intro h
    rcases Finset.mem_insert.mp h with equal|early
    · exact (ne_of_lt uv) equal
    · exact (not_lt_of_ge iu.le) ((members u).mp early).2.1
  have dv : v∉S := by
    intro h
    exact (not_lt_of_ge (iu.trans uv).le) ((members v).mp h).2.1
  have sub : insert u (insert v S)⊆Z := by
    intro l h
    rcases Finset.mem_insert.mp h with rfl|old
    · exact Finset.mem_erase.mpr ⟨u0,mem_physicalZeroSites.mpr bu⟩
    rcases Finset.mem_insert.mp old with rfl|old
    · exact Finset.mem_erase.mpr ⟨v0,mem_physicalZeroSites.mpr bv⟩
    obtain ⟨l0,_,raw⟩ := (members l).mp old
    exact Finset.mem_erase.mpr ⟨l0,mem_physicalZeroSites.mpr raw⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem du,Finset.card_insert_of_notMem dv] at cap
  exact cap

#print axioms clean_tracked_cubic_axis_requires_two_raw_before_second
#print axioms two_later_raw_increase_total_internal_count

namespace ERK12.WidthEighteen

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Select a genuinely new second living stage. The known three-rows
bundle is used only for nonemptiness, not as a chronology certificate. -/
private theorem actual_second_distinct_nonzero_living
    (ho : HasOrder 12 A b) {i : Fin 18}
    (first : ∀ l < i,b l≠0 → nodes A l=0) :
    ∃ j : Fin 18,i < j ∧ b j≠0 ∧ nodes A j≠0 ∧ nodes A j≠nodes A i ∧
      ∀ l < j,b l≠0 → nodes A l=0 ∨ nodes A l=nodes A i := by
  classical
  obtain ⟨a,E⟩ := actual_three_living_chronology_of_signed_score_floor
    (actual_original_six_nonunit_signed_score_floor ho)
  let S := Finset.univ.filter (fun j : Fin 18=>b j≠0 ∧ nodes A j≠0 ∧ nodes A j≠nodes A i)
  have notEmpty : S.Nonempty := by
    by_cases eq : nodes A (a 0)=nodes A i
    · have d : nodes A (a 1)≠nodes A i := by
        intro atI
        have neq : (1:Fin 3)≠0 := by decide
        exact neq (E.separate (atI.trans eq.symm))
      exact ⟨a 1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,E.live 1,E.nonzero 1,d⟩⟩
    · exact ⟨a 0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,E.live 0,E.nonzero 0,eq⟩⟩
  let j := S.min' notEmpty
  obtain ⟨bj,cz,yx⟩ := (Finset.mem_filter.mp (S.min'_mem notEmpty)).2
  have ij : i≤j := by
    by_contra! earlier
    exact cz (first j earlier bj)
  refine ⟨j,lt_of_le_of_ne ij (fun same=>yx (congrArg (nodes A) same.symm)),bj,cz,yx,?_⟩
  intro l before live
  by_cases zero : nodes A l=0
  · exact Or.inl zero
  · refine Or.inr ?_
    by_contra missing
    have inS : l∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,live,zero,missing⟩
    exact (not_le_of_gt before) (S.min'_le l inS)

/-- In the entirely raw exact-eight width-eighteen chart, the
actual last-active stage of a normalized tracked first prefix is
off its cubic axis. Its pure cubic rank is two at prefix width
eight, and at most three at prefix width nine. No terminal-axis
assumption on the original order-twelve tableau is made. -/
theorem actual_entire_raw_exact_eight_tracked_prefix_off_axis
    (strict : ∀ l m,l≤m → A l m=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8)
    {i : Fin 18} (bi : b i≠0) (cx : nodes A i≠0)
    (first : ∀ l < i,b l≠0 → nodes A l=0)
    {m : ℕ} (count : (originalInternalRawBefore b i).card=m)
    (R : TrackedRawPrefixRepresentatives b i m)
    {t : Fin (m+1)} (last : LastActive (trackedRawOrderSixWeight A i R) t) :
    let B := trackedRawOrderSixMatrix A i R
    coordinate (K:=K) t∉treeSpace B 3 ∧
      finrank K (zeroSpace B 3)+6≤m+1 ∧
      ((m=7 ∧ finrank K (zeroSpace B 3)=2) ∨
        (m=8 ∧ (finrank K (zeroSpace B 3)=2 ∨ finrank K (zeroSpace B 3)=3))) := by
  classical
  dsimp only
  let B := trackedRawOrderSixMatrix A i R
  have countLow : 7≤m := count ▸ actual_entirely_raw_eight_first_living_has_seven_raw
    strict ho raw eight bi cx first
  have sub : originalInternalRawBefore b i⊆(physicalZeroSites b).erase 0 := by
    intro l hh
    obtain ⟨_,origin,_,z⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_erase.mpr ⟨origin,mem_physicalZeroSites.mpr z⟩
  have countHigh : m≤8 := by
    have cap := Finset.card_le_card sub
    rwa [count,eight] at cap
  have clean (l : Fin 18) (live : b l≠0) (w : Fin 18→K) (p : w∈zeroSpace A 6) : w l=0 :=
    (mul_eq_zero.mp (mem_ghostSpace.mp (raw p) l)).resolve_left live
  obtain ⟨j,ij,bj,cy,yx,second⟩ := actual_second_distinct_nonzero_living ho first
  have off : coordinate (K:=K) t∉treeSpace B 3 := by
    intro on
    obtain ⟨u,v,iu,uv,_,bu,bv⟩ := clean_tracked_cubic_axis_requires_two_raw_before_second
      strict ho (by decide) clean ij bi bj cx cy yx first second R last on
    have paid := two_later_raw_increase_total_internal_count iu uv bu bv
    rw [count,eight] at paid
    omega
  obtain ⟨sB,oB⟩ := tracked_raw_order_six_prefix_paid strict clean bi cx first R
  have high : finrank K (zeroSpace B 3)+6≤m+1 :=
    order_six_off_terminal_axis_pure_cubic_width_debit sB oB last off
  have low : 2≤finrank K (zeroSpace B 3) := zeroSpace_finrank sB oB (n:=2) (by decide)
  change coordinate (K:=K) t∉treeSpace B 3 ∧
      finrank K (zeroSpace B 3)+6≤m+1 ∧
      ((m=7 ∧ finrank K (zeroSpace B 3)=2) ∨
        (m=8 ∧ (finrank K (zeroSpace B 3)=2 ∨ finrank K (zeroSpace B 3)=3)))
  exact ⟨off,high,by omega⟩

#print axioms actual_entire_raw_exact_eight_tracked_prefix_off_axis

end ERK12.WidthEighteen
end
end RKResearch.Certified.Graded
end
