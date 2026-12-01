module
public import ERKNativeClockBlockEventSet

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- The kth distinct physical detection occurs on one original
row, with exactly k−1 detections at its input and k at its
output. No silent or repeated predecessor is dropped. -/
theorem literal_clock_block_event_threshold
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v : K→Fin s→K}
    (cut : Fin s) {k : ℕ} (positive : 0<k)
    (room : k ≤ (clockBlockEventSet c U v cut.val).card) :
    ∃ (i o : Fin s),o ≤ cut ∧ o.val=i.val+1 ∧
      (clockBlockEventSet c U v i.val).card+1=k ∧
      (clockBlockEventSet c U v o.val).card=k ∧
      c i ∉ clockBlockEventSet c U v i.val ∧
      clockBlockEventSet c U v o.val=insert (c i) (clockBlockEventSet c U v i.val) := by
  let B := clockBlockEventSet c U v
  let hit (n : ℕ) := ∃ j : Fin s,j.val=n ∧ j ≤ cut ∧ k ≤ (B n).card
  have ex : ∃ n,hit n := ⟨cut.val,cut,rfl,le_rfl,room⟩
  obtain ⟨o,ov,oc,actual⟩ := Nat.find_spec ex
  have empty : B 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a seen
    exact (mem_clock_block_event_set.mp seen) (blockMatch_at_empty_prefix c (v a) U a)
  have pos : 0<o.val := by
    by_contra no
    have z : o.val=0 := by omega
    rw [←ov,z,empty,Finset.card_empty] at actual
    omega
  let i : Fin s := ⟨o.val-1,(Nat.sub_le _ _).trans_lt o.isLt⟩
  have jump : o.val=i.val+1 := by dsimp [i]; omega
  have ile : i ≤ o := Nat.sub_le _ _
  have inSmall : (B i.val).card<k := by
    by_contra no
    have small : i.val<Nat.find ex := by rw [←ov,jump]; exact Nat.lt_succ_self _
    exact (Nat.find_min ex small) ⟨i,rfl,ile.trans oc,Nat.le_of_not_gt no⟩
  have growth : B (i.val+1)≠B i.val := by
    rw [←jump]
    intro same
    rw [←ov,same] at actual
    omega
  obtain ⟨new,shape⟩ := clock_block_event_set_grows_by_exactly_one i growth
  have outset : B o.val=insert (c i) (B i.val) := by rw [jump]; exact shape
  have grow : (B o.val).card=(B i.val).card+1 := by
    rw [outset,Finset.card_insert_of_notMem new]
  have reached : k ≤ (B o.val).card := by
    change k ≤ (B (Nat.find ex)).card at actual
    simpa only [←ov] using actual
  have beforeExact : (B i.val).card+1=k := by omega
  have afterExact : (B o.val).card=k := by omega
  exact ⟨i,o,oc,jump,beforeExact,afterExact,new,outset⟩

#print axioms literal_clock_block_event_threshold
end
end RKCert.Endpoint
end
