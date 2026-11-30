module
public import ERKNativeClockBlockLinearReads
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

def clockBlockEventSet (c : Fin s→K) (U : Submodule K (Fin s→K))
    (v : K→Fin s→K) (n : ℕ) : Finset K :=
  (Finset.univ.image c).filter (fun a=>¬blockMatch c (v a) U a n)

theorem event_clock_has_actual_measured_row {c : Fin s→K} {U : Submodule K (Fin s→K)}
    {v : Fin s→K} {n : ℕ} {a : K}
    (fail : ¬blockMatch c v U a n) : ∃ i : Fin s,i.val<n ∧ c i=a := by
  by_contra none
  exact fail ⟨0,U.zero_mem,fun i hi label=>(none ⟨i,hi,label⟩).elim⟩

theorem mem_clock_block_event_set {c : Fin s→K} {U : Submodule K (Fin s→K)}
    {v : K→Fin s→K} {n : ℕ} {a : K} :
    a ∈ clockBlockEventSet c U v n ↔ ¬blockMatch c (v a) U a n := by
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro fail
    obtain ⟨i,_,label⟩ := event_clock_has_actual_measured_row fail
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,label⟩,fail⟩

theorem clock_block_event_set_mono (c : Fin s→K) (U : Submodule K (Fin s→K))
    (v : K→Fin s→K) {n m : ℕ} (le : n ≤ m) :
    clockBlockEventSet c U v n ⊆ clockBlockEventSet c U v m := by
  intro a ha
  apply mem_clock_block_event_set.mpr
  intro clear
  exact mem_clock_block_event_set.mp ha (blockMatch_of_earlier_prefix le clear)

/-- Any event newly occurring at the one-row advance must
be on the newly measured literal row's genuine clock. -/
theorem clock_block_event_set_grows_by_exactly_one
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v : K→Fin s→K} (i : Fin s)
    (changeSet : clockBlockEventSet c U v (i.val+1) ≠ clockBlockEventSet c U v i.val) :
    c i ∉ clockBlockEventSet c U v i.val ∧
      clockBlockEventSet c U v (i.val+1)=insert (c i) (clockBlockEventSet c U v i.val) := by
  let B := clockBlockEventSet c U v i.val
  let C := clockBlockEventSet c U v (i.val+1)
  have mono : B ⊆ C := clock_block_event_set_mono c U v (Nat.le_succ _)
  have only (a : K) (inC : a ∈ C) (notB : a ∉ B) : c i=a := by
    have old : blockMatch c (v a) U a i.val :=
      not_not.mp (fun no=>notB (mem_clock_block_event_set.mpr no))
    exact clock_of_first_failed_actual_read i old (mem_clock_block_event_set.mp inC)
  have extra : ∃ a,a ∈ C ∧ a ∉ B := by
    by_contra no
    apply changeSet
    refine Finset.Subset.antisymm ?_ mono
    intro a ha
    by_contra off
    exact no ⟨a,ha,off⟩
  obtain ⟨a,inC,notB⟩ := extra
  have e := only a inC notB
  refine ⟨e.symm ▸ notB,Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    by_cases before : x ∈ B
    · exact Finset.mem_insert_of_mem before
    · exact Finset.mem_insert.mpr (Or.inl (only x hx before).symm)
  · intro x hx
    rcases Finset.mem_insert.mp hx with hx|hx
    · rwa [hx,e]
    · exact mono hx

/-- Select the literal next event, with no skipped change.
The pre-event set is the previously established plateau. -/
theorem clock_block_event_set_next_step
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v : K→Fin s→K} {base cut : Fin s}
    (order : base ≤ cut) (more : clockBlockEventSet c U v cut.val ≠ clockBlockEventSet c U v base.val) :
    ∃ oldRow : Fin s, ∃ newStop : Fin s,
      (base ≤ oldRow) ∧ (newStop ≤ cut) ∧ (newStop.val = oldRow.val+1) ∧
      (clockBlockEventSet c U v oldRow.val = clockBlockEventSet c U v base.val) ∧
      (c oldRow ∉ clockBlockEventSet c U v oldRow.val) ∧
      (clockBlockEventSet c U v newStop.val = insert (c oldRow) (clockBlockEventSet c U v oldRow.val)) := by
  let B := clockBlockEventSet c U v base.val
  let changed (n : ℕ) := base.val ≤ n ∧ ∃ j : Fin s,j.val=n ∧ j ≤ cut ∧
    clockBlockEventSet c U v n ≠ B
  have someChange : ∃ n,changed n := ⟨cut.val,order,cut,rfl,le_rfl,more⟩
  obtain ⟨laterThanBase,o,ov,oc,diff⟩ := Nat.find_spec someChange
  have bcast : base.val<o.val := by
    have le : base.val ≤ o.val := by rwa [ov]
    apply lt_of_le_of_ne le
    intro e
    apply diff
    rw [←ov,←e]
  let i : Fin s := ⟨o.val-1,(Nat.sub_le _ _).trans_lt o.isLt⟩
  have step : o.val=i.val+1 := by dsimp [i]; omega
  have ib : base ≤ i := by change base.val ≤ o.val-1; omega
  have io : i ≤ o := Nat.sub_le _ _
  have old : clockBlockEventSet c U v i.val=B := by
    by_contra ne
    have small : i.val < Nat.find someChange := by
      rw [←ov,step]
      exact Nat.lt_succ_self _
    exact (Nat.find_min someChange small) ⟨ib,i,rfl,io.trans oc,ne⟩
  have new : clockBlockEventSet c U v (i.val+1) ≠ clockBlockEventSet c U v i.val := by
    rw [←step,old,ov]
    exact diff
  have done := clock_block_event_set_grows_by_exactly_one i new
  refine ⟨i,o,ib,oc,step,old,done.1,?_⟩
  rw [step]
  exact done.2

#print axioms clock_block_event_set_grows_by_exactly_one
#print axioms clock_block_event_set_next_step
end
end RKCert.Endpoint
end
