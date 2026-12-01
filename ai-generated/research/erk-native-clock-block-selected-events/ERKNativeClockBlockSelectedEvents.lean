module
public import ERKNativeClockBlockEventThreshold

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

theorem clock_block_events_restrict_features
    (c : Fin s→K) (U : Submodule K (Fin s→K)) (v : K→Fin s→K)
    (M : Finset K) (n : ℕ) :
    clockBlockEventSet c U (fun x=>if x∈M then v x else 0) n=
      (clockBlockEventSet c U v n).filter (fun x=>x∈M) := by
  ext a
  rw [mem_clock_block_event_set,Finset.mem_filter,mem_clock_block_event_set]
  by_cases aM : a∈M
  · rw [ite_eq_left aM]
    simp only [aM,and_true]
  · rw [ite_eq_right aM]
    have clear : blockMatch c 0 U a n := ⟨0,U.zero_mem,fun _ _ _=>rfl⟩
    simp only [clear,aM,not_true_eq_false,and_false]

/-- At the true last selected event, the original input misses exactly
one selected numeric label. Nonselected rows and repeats remain in
their original positions. The full original event set also advances
by exactly that loud clock, not by a selected representative. -/
theorem literal_last_selected_clock_event
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v : K→Fin s→K}
    {M : Finset K} {stop : Fin s} (pos : 0<M.card)
    (all : M ⊆ clockBlockEventSet c U v stop.val) :
    ∃ i o : Fin s,o ≤ stop ∧ o.val=i.val+1 ∧
      c i∈M ∧ c i∉clockBlockEventSet c U v i.val ∧
      clockBlockEventSet c U v o.val=insert (c i) (clockBlockEventSet c U v i.val) ∧
      M \ clockBlockEventSet c U v i.val={c i} := by
  let B := clockBlockEventSet c U v
  let w (x : K) := if x∈M then v x else 0
  let S := clockBlockEventSet c U w
  have mask (n : ℕ) : S n=(B n).filter (fun x=>x∈M) :=
    clock_block_events_restrict_features c U v M n
  have sub (n : ℕ) : S n⊆M := by
    rw [mask]
    exact fun _ h=>(Finset.mem_filter.mp h).2
  have complete : S stop.val=M := by
    refine Finset.Subset.antisymm (sub _) ?_
    intro x xm
    rw [mask]
    exact Finset.mem_filter.mpr ⟨all xm,xm⟩
  have enough : M.card ≤ (S stop.val).card := by rw [complete]
  obtain ⟨i,o,oc,jump,_,ocd,fresh,shape⟩ :=
    literal_clock_block_event_threshold (v:=w) stop pos enough
  change (S o.val).card=M.card at ocd
  change c i∉S i.val at fresh
  change S o.val=insert (c i) (S i.val) at shape
  have done : S o.val=M := Finset.eq_of_subset_of_card_le (sub _) (le_of_eq ocd.symm)
  have inc : c i∈M := by rw [←done,shape]; exact Finset.mem_insert_self _ _
  have onew : c i∈B o.val := by
    have seen : c i∈S o.val := done.symm ▸ inc
    rw [mask] at seen
    exact (Finset.mem_filter.mp seen).1
  have iold : c i∉B i.val := by
    intro seen
    apply fresh
    rw [mask]
    exact Finset.mem_filter.mpr ⟨seen,inc⟩
  have gain : B (i.val+1)≠B i.val := by
    rw [←jump]
    intro sam
    rw [sam] at onew
    exact iold onew
  have shapeAll : B o.val=insert (c i) (B i.val) := by
    rw [jump]
    exact (clock_block_event_set_grows_by_exactly_one (v:=v) i gain).2
  refine ⟨i,o,oc,jump,inc,iold,shapeAll,?_⟩
  change M \ B i.val={c i}
  ext x
  constructor
  · intro hx
    obtain ⟨xm,xb⟩ := Finset.mem_sdiff.mp hx
    have yes := xm
    rw [←done,shape] at yes
    rcases Finset.mem_insert.mp yes with same|before
    · exact Finset.mem_singleton.mpr same
    · rw [mask] at before
      exact (xb (Finset.mem_filter.mp before).1).elim
  · intro hx
    rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_sdiff.mpr ⟨inc,iold⟩

#print axioms clock_block_events_restrict_features
#print axioms literal_last_selected_clock_event
end
end RKCert.Endpoint
end
