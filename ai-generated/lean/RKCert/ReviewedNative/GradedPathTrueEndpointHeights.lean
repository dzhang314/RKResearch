module

public import RKCert.ReviewedNative.GradedPathHeightForwardProfile

@[expose] public section
/-! Both heights are maxima of walks in the original graph. The rear
height uses the actual output weights and is attained on active rows,
including rows whose own output weight is zero. -/
namespace RKResearch.Certified.GradedPathHeight
variable {I R : Type*} [Zero R] {N : Matrix I I R} {b : I→R}

noncomputable def longestOutgoing (N : Matrix I I R) (b : I→R) (H : ℕ) (i : I) : ℕ := by
  classical
  exact Nat.findGreatest (fun r=>Steps N b r i) H

theorem outgoing_le (H : ℕ) (i : I) : longestOutgoing N b H i≤H := by
  classical
  exact Nat.findGreatest_le _

theorem outgoing_attained {H : ℕ} (no : ∀j,¬Steps N b (H+1) j) {i : I}
    (active : ∃ t,Steps N b t i) : Steps N b (longestOutgoing N b H i) i := by
  classical
  obtain ⟨t,h⟩:=active
  exact Nat.findGreatest_spec (P:=fun r=>Steps N b r i) (walk_bound no h) h

theorem outgoing_greatest {H t : ℕ} (no : ∀j,¬Steps N b (H+1) j) {i : I}
    (h : Steps N b t i) : t≤longestOutgoing N b H i := by
  classical
  exact Nat.le_findGreatest (walk_bound no h) h

theorem true_height_budget {H : ℕ} (no : ∀j,¬Steps N b (H+1) j) {i : I}
    (active : ∃ t,Steps N b t i) : longestIncoming N H i+longestOutgoing N b H i≤H := by
  obtain ⟨_,p⟩:=append_to_output (incoming_attained H i) (outgoing_attained no active)
  exact walk_bound no p

/-- A row lies on some longest output-live walk exactly when its two
true heights consume the full depth. No single walk is required to visit
all such rows. -/
theorem on_full_walk_iff {H : ℕ} (no : ∀j,¬Steps N b (H+1) j) {i : I} (active : ∃t,Steps N b t i) :
    (∃ k t,k+t=H ∧ Arrives N k i ∧ Steps N b t i) ↔
      longestIncoming N H i+longestOutgoing N b H i=H := by
  constructor
  · rintro ⟨k,t,eq,a,bh⟩
    have inc:=incoming_greatest no active a
    have out:=outgoing_greatest no bh
    have cap:=true_height_budget no active
    omega
  · exact fun h=>⟨_,_,h,incoming_attained H i,outgoing_attained no active⟩

end RKResearch.Certified.GradedPathHeight
