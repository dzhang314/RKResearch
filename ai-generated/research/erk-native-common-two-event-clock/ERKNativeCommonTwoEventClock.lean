module
public import ERKNativeClockBlockEventSet

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

def commonOpeningFeature (J : Finset K) (w : Fin d→K) (a : K) : Fin d→K :=
  if a∈J then w else 0

def commonResidualFeature (J : Finset K) (w : Fin d→K) (z : K→K)
    (ordinary : K→Fin d→K) (a : K) : Fin d→K :=
  if a∈J then 1-z a • w else ordinary a

/-- There are two distinct clocks of the local *event* count,
not two distinct numerical labels: opening an actual common
fibre makes its head loud while preserving the selected tie. -/
def ActualCommonFirstTies (c : Fin d→K) (U : Submodule K (Fin d→K))
    (J : Finset K) (w : Fin d→K) (z : K→K) : Prop :=
  ∀ a∈J,∃ i : Fin d,blockMatch c 1 U a i.val ∧ blockMatch c w U a i.val ∧
    ¬blockMatch c w U a (i.val+1) ∧ blockMatch c (1-z a • w) U a (i.val+1)

theorem mem_common_opening_event
    {c : Fin d→K} {U : Submodule K (Fin d→K)} {J : Finset K}
    {w : Fin d→K} {a : K} {n : ℕ} :
    a∈clockBlockEventSet c U (commonOpeningFeature J w) n ↔ a∈J ∧ ¬blockMatch c w U a n := by
  rw [mem_clock_block_event_set]
  by_cases on : a∈J
  · rw [commonOpeningFeature,ite_eq_left on]
    simp only [on,true_and]
  · rw [commonOpeningFeature,ite_eq_right on]
    have no : blockMatch c 0 U a n := blockMatch_zero_read
    simp only [no,on,not_true_eq_false,false_and]

theorem mem_common_residual_event
    {c : Fin d→K} {U : Submodule K (Fin d→K)} {J : Finset K}
    {w : Fin d→K} {z : K→K} {ordinary : K→Fin d→K} {a : K} {n : ℕ}
    (aJ : a∈J) :
    a∈clockBlockEventSet c U (commonResidualFeature J w z ordinary) n ↔
      ¬blockMatch c (1-z a • w) U a n := by
  rw [mem_clock_block_event_set,commonResidualFeature,ite_eq_left aJ]

theorem mem_ordinary_residual_event
    {c : Fin d→K} {U : Submodule K (Fin d→K)} {J : Finset K}
    {w : Fin d→K} {z : K→K} {ordinary : K→Fin d→K} {a : K} {n : ℕ}
    (outside : a∉J) :
    a∈clockBlockEventSet c U (commonResidualFeature J w z ordinary) n ↔
      ¬blockMatch c (ordinary a) U a n := by
  rw [mem_clock_block_event_set,commonResidualFeature,ite_eq_right outside]

theorem common_head_clear_implies_scalar_clear
    {c : Fin d→K} {U : Submodule K (Fin d→K)} {J : Finset K}
    {w : Fin d→K} {z : K→K} (ties : ActualCommonFirstTies c U J w z)
    {a : K} (aJ : a∈J) {n : ℕ} (clear : blockMatch c w U a n) :
    blockMatch c 1 U a n := by
  obtain ⟨i,old,_,loud,_⟩ := ties a aJ
  have room : n ≤ i.val := by
    by_contra crossed
    exact loud (blockMatch_of_earlier_prefix (by omega) clear)
  exact blockMatch_of_earlier_prefix room old

/-- A single literal measured row cannot both open a common
head and break its first tie. Distinct numerical labels cannot
be responsible for two changes on that same row either. -/
theorem common_two_clock_events_no_double_jump
    {c : Fin d→K} {U : Submodule K (Fin d→K)} {J : Finset K}
    {w : Fin d→K} {z : K→K} (ties : ActualCommonFirstTies c U J w z)
    (ordinary : K→Fin d→K) (i : Fin d) :
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z ordinary)
    O (i.val+1)=O i.val ∨ B (i.val+1)=B i.val := by
  dsimp only
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z ordinary)
  by_cases stayed : O (i.val+1)=O i.val
  · exact Or.inl stayed
  right
  by_contra breaks
  change B (i.val+1)≠B i.val at breaks
  obtain ⟨notO,oEq⟩ := clock_block_event_set_grows_by_exactly_one i stayed
  obtain ⟨_,bEq⟩ := clock_block_event_set_grows_by_exactly_one i breaks
  change O (i.val+1)=insert (c i) (O i.val) at oEq
  change B (i.val+1)=insert (c i) (B i.val) at bEq
  have seenO : c i∈O (i.val+1) := by rw [oEq]; exact Finset.mem_insert_self _ _
  obtain ⟨inJ,newHead⟩ := mem_common_opening_event.mp seenO
  have oldHead : blockMatch c w U (c i) i.val :=
    not_not.mp (fun fail=>notO (mem_common_opening_event.mpr ⟨inJ,fail⟩))
  obtain ⟨j,_,clear,fail,tie⟩ := ties (c i) inJ
  have ij : i.val≤j.val := by
    by_contra crossed
    exact fail (blockMatch_of_earlier_prefix (by omega) oldHead)
  have ji : j.val ≤ i.val := by
    by_contra crossed
    exact newHead (blockMatch_of_earlier_prefix (by omega) clear)
  have same : j.val=i.val := Nat.le_antisymm ji ij
  have seenB : c i∈B (i.val+1) := by rw [bEq]; exact Finset.mem_insert_self _ _
  rw [same] at tie
  exact (mem_common_residual_event inJ).mp seenB tie

/-- A detected common residual is the completed local condition,
not a second independent condition on an unbegun feature. -/
theorem common_residual_loud_forces_independent_reads
    {c : Fin d→K} {U : Submodule K (Fin d→K)} {J : Finset K}
    {w : Fin d→K} {z : K→K} {ordinary : K→Fin d→K}
    (ties : ActualCommonFirstTies c U J w z)
    {a : K} (aJ : a∈J) {n : ℕ}
    (after : a∈clockBlockEventSet c U (commonResidualFeature J w z ordinary) n) :
    ∀ p q : K,blockMatch c (p • (1:Fin d→K)+q • w) U a n → p=0 ∧ q=0 := by
  have breaks := (mem_common_residual_event aJ).mp after
  obtain ⟨i,_,_,loud,tie⟩ := ties a aJ
  have room : i.val+1≤n := by
    by_contra small
    exact breaks (blockMatch_of_earlier_prefix (by omega) tie)
  exact first_tie_failure_forces_independent_read room tie loud breaks

#print axioms common_head_clear_implies_scalar_clear
#print axioms common_two_clock_events_no_double_jump
#print axioms common_residual_loud_forces_independent_reads
end
end RKCert.Endpoint
end
