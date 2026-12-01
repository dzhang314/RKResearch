module
public import ERKNativeCommonTwoEventClock

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

private theorem event_card_le_succ_of_previous
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v : K→Fin s→K} (i : Fin s) :
    (clockBlockEventSet c U v (i.val+1)).card≤(clockBlockEventSet c U v i.val).card+1 := by
  by_cases same : clockBlockEventSet c U v (i.val+1)=clockBlockEventSet c U v i.val
  · rw [same]; exact Nat.le_succ _
  obtain ⟨fresh,e⟩ := clock_block_event_set_grows_by_exactly_one i same
  rw [e,Finset.card_insert_of_notMem fresh]

private theorem event_card_at_empty_prefix
    (c : Fin s→K) (U : Submodule K (Fin s→K)) (v : K→Fin s→K) :
    (clockBlockEventSet c U v 0).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  exact fun x h=>(mem_clock_block_event_set.mp h) (blockMatch_at_empty_prefix c (v x) U x)

/-- Least number of distinct opening plus residual events on a
one-row advance. Unlike a single event set, the same common label
can participate at two different physical rows, never the same row. -/
theorem literal_two_clock_event_threshold
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v w : K→Fin s→K}
    (cut : Fin s) {k : ℕ} (positive : 0<k)
    (single : ∀ i : Fin s,i < cut →
      clockBlockEventSet c U v (i.val+1)=clockBlockEventSet c U v i.val ∨
      clockBlockEventSet c U w (i.val+1)=clockBlockEventSet c U w i.val)
    (enough : k≤(clockBlockEventSet c U v cut.val).card+
      (clockBlockEventSet c U w cut.val).card) :
    let F (n : ℕ) := (clockBlockEventSet c U v n).card+(clockBlockEventSet c U w n).card
    ∃ i o : Fin s,o ≤ cut ∧ o.val=i.val+1 ∧ F i.val+1=k ∧ F o.val=k := by
  dsimp only
  let F (n : ℕ) := (clockBlockEventSet c U v n).card+(clockBlockEventSet c U w n).card
  have zero : F 0=0 := by
    dsimp only [F]
    rw [event_card_at_empty_prefix,event_card_at_empty_prefix]
  have step (j : ℕ) (lt : j<cut.val) : F (j+1)≤F j+1 := by
    let i : Fin s := ⟨j,lt.trans cut.isLt⟩
    have first := event_card_le_succ_of_previous (U:=U) (v:=v) (c:=c) i
    have second := event_card_le_succ_of_previous (U:=U) (v:=w) (c:=c) i
    have atMost := single i (show i < cut from lt)
    change F (i.val+1)≤F i.val+1
    dsimp only [F]
    rcases atMost with h|h <;> rw [h] <;> omega
  have natural (n : ℕ) (crossed : k≤F n)
      (serial : ∀ i<n,F (i+1)≤F i+1) : ∃ i,i<n ∧ F i+1=k ∧ F (i+1)=k := by
    induction n with
    | zero => rw [zero] at crossed; omega
    | succ n ih =>
      by_cases earlier : k≤F n
      · obtain ⟨i,il,old,new⟩ := ih earlier (fun j jl=>serial j (jl.trans (Nat.lt_succ_self _)))
        exact ⟨i,il.trans (Nat.lt_succ_self _),old,new⟩
      · have bound := serial n (Nat.lt_succ_self _)
        exact ⟨n,Nat.lt_succ_self _,by omega,by omega⟩
  obtain ⟨j,jc,old,new⟩ := natural cut.val enough step
  let i : Fin s := ⟨j,jc.trans cut.isLt⟩
  let o : Fin s := ⟨j+1,(Nat.succ_le_of_lt jc).trans_lt cut.isLt⟩
  exact ⟨i,o,Nat.succ_le_of_lt jc,rfl,old,new⟩

/-- Two coupled finite event sets plateau individually if the
literal prefixes are ordered and their total budget is equal. -/
theorem two_clock_event_sets_constant_on_equal_total
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v w : K→Fin s→K}
    {m n : ℕ} (le : m≤n)
    (total : (clockBlockEventSet c U v m).card+(clockBlockEventSet c U w m).card=
      (clockBlockEventSet c U v n).card+(clockBlockEventSet c U w n).card) :
    clockBlockEventSet c U v m=clockBlockEventSet c U v n ∧
      clockBlockEventSet c U w m=clockBlockEventSet c U w n := by
  have vv := clock_block_event_set_mono c U v le
  have ww := clock_block_event_set_mono c U w le
  have vl := Finset.card_le_card vv
  have wl := Finset.card_le_card ww
  exact ⟨Finset.eq_of_subset_of_card_le vv (by omega),Finset.eq_of_subset_of_card_le ww (by omega)⟩

#print axioms literal_two_clock_event_threshold
#print axioms two_clock_event_sets_constant_on_equal_total
end
end RKCert.Endpoint
end
