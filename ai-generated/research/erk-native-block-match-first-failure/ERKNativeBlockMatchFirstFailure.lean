module
public import ERKNativeClockBlockEventSet

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- Find the literal first loss of a fixed block match between
two physical cuts, not a selected representative of its clock. -/
theorem literal_first_block_match_failure
    {c : Fin s→K} {v : Fin s→K} {U : Submodule K (Fin s→K)} {a : K}
    {base last : Fin s} (le : base ≤ last)
    (before : blockMatch c v U a base.val) (failed : ¬blockMatch c v U a last.val) :
    ∃ i o : Fin s,base ≤ i ∧ o ≤ last ∧ o.val=i.val+1 ∧ c i=a ∧
      blockMatch c v U a i.val ∧ ¬blockMatch c v U a o.val := by
  let chooseFeature (x : K) := if x=a then v else 0
  let B := clockBlockEventSet c U chooseFeature
  have same (n : ℕ) : a∈B n ↔ ¬blockMatch c v U a n := by
    change a∈clockBlockEventSet c U chooseFeature n ↔ _
    rw [mem_clock_block_event_set]
    rw [show chooseFeature a=v by exact ite_eq_left rfl]
  have elsewhere (x : K) (ne : x≠a) (n : ℕ) : x∉B n := by
    intro seen
    have m := mem_clock_block_event_set.mp seen
    change ¬blockMatch c (chooseFeature x) U x n at m
    rw [show chooseFeature x=0 by exact ite_eq_right ne] at m
    exact m blockMatch_zero_read
  have changed : B last.val≠B base.val := by
    intro eq
    have m := (same last.val).mpr failed
    rw [eq] at m
    exact (same base.val).mp m before
  obtain ⟨i,o,old,stop,step,plateau,fresh,growth⟩ :=
    clock_block_event_set_next_step (c:=c) (U:=U) (v:=chooseFeature) le changed
  change B o.val=insert (c i) (B i.val) at growth
  have heard : c i∈B o.val := by rw [growth]; exact Finset.mem_insert_self _ _
  have atA : c i=a := by
    by_contra other
    exact elsewhere _ other _ heard
  have oldClear : blockMatch c v U a i.val := by
    by_contra fail
    have m := (same i.val).mpr fail
    change B i.val=B base.val at plateau
    rw [plateau] at m
    exact (same base.val).mp m before
  have newFail : ¬blockMatch c v U a o.val := (same o.val).mp (atA ▸ heard)
  exact ⟨i,o,old,stop,step,atA,oldClear,newFail⟩

#print axioms literal_first_block_match_failure
end
end RKCert.Endpoint
end
