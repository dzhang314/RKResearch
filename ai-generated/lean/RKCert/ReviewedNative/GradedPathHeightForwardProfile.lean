module

public import RKCert.ReviewedNative.GradedPathHeightProfile

@[expose] public section
/-! The height here is the longest incoming walk, not the complement of
the longest outgoing walk. Vertices need not lie on a longest walk. -/
namespace RKResearch.Certified.GradedPathHeight
variable {I R : Type*} [Zero R] {N : Matrix I I R} {b : I→R}

def Arrives (N : Matrix I I R) : ℕ→I→Prop
  | 0,_=>True
  | n+1,i=>∃ j,N i j≠0 ∧ Arrives N n j

theorem append_to_output {k t : ℕ} {j : I} (inc : Arrives N k j) (out : Steps N b t j) :
    ∃ i,Steps N b (k+t) i := by
  induction k generalizing j t with
  | zero => exact ⟨j,by simpa only [Nat.zero_add] using out⟩
  | succ n ih =>
    obtain ⟨i,e,earlier⟩:=inc
    have next : Steps N b (t+1) i:=⟨j,e,out⟩
    simpa only [Nat.succ_add,Nat.add_succ] using ih earlier next

theorem output_suffix {n : ℕ} (k : ℕ) {i : I} (w : Steps N b (k+n) i) :
    ∃ j, Steps N b n j := by
  induction k generalizing i with
  | zero => exact ⟨i,by simpa only [Nat.zero_add] using w⟩
  | succ k ih =>
    rw [Nat.succ_add] at w
    obtain ⟨j,_,p⟩:=w
    exact ih p

theorem walk_bound {H n : ℕ} (no : ∀ j,¬Steps N b (H+1) j) {i : I} (v : Steps N b n i) :
    n≤H := by
  by_contra! hi
  rw [show n=(n-(H+1))+(H+1) by omega] at v
  obtain ⟨j,hj⟩:=output_suffix _ v
  exact no j hj

theorem incoming_bound {H n : ℕ} (no : ∀ j,¬Steps N b (H+1) j) {i : I}
    (live : ∃ t,Steps N b t i) (w : Arrives N n i) : n≤H := by
  obtain ⟨t,tail⟩:=live
  obtain ⟨j,p⟩:=append_to_output w tail
  have bound:=walk_bound no p
  omega

noncomputable def longestIncoming (N : Matrix I I R) (H : ℕ) (i : I) : ℕ := by
  classical
  exact Nat.findGreatest (fun n=>Arrives N n i) H

theorem incoming_attained (H : ℕ) (i : I) : Arrives N (longestIncoming N H i) i := by
  classical
  unfold longestIncoming
  exact Nat.findGreatest_spec (P:=fun n=>Arrives N n i) (Nat.zero_le H) (show Arrives N 0 i from True.intro)

theorem incoming_greatest {H : ℕ} (no : ∀ j,¬Steps N b (H+1) j)
    {i : I} (live : ∃ t,Steps N b t i) {k : ℕ} (w : Arrives N k i) :
    k≤longestIncoming N H i := by
  classical
  exact Nat.le_findGreatest (incoming_bound no live w) w

noncomputable def forwardProfile {H : ℕ} (no : ∀ j,¬Steps N b (H+1) j) : Profile N b H := by
  classical
  refine ⟨(fun i=>∃ t,Steps N b t i),longestIncoming N H,fun i _=>Nat.findGreatest_le _,?_,?_⟩
  · exact fun i h=>⟨0,h⟩
  · intro i j live edge
    obtain ⟨t,tail⟩:=live
    have w : Arrives N (longestIncoming N H j+1) i:=⟨j,edge,incoming_attained H j⟩
    exact ⟨⟨t+1,i,edge,tail⟩,incoming_greatest no ⟨t,tail⟩ w⟩

end RKResearch.Certified.GradedPathHeight
