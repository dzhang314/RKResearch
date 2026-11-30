module

public import BetaRoot0_0
public import BetaRoot0_1
public import BetaRoot0_2
public import BetaRoot0_3
public import BetaRoot0_4
public import BetaRoot0_5
public import BetaRoot0_6
public import BetaRoot0_7
public import BetaRoot1_0
public import BetaRoot1_1
public import BetaRoot1_2
public import BetaRoot1_3
public import BetaRoot1_4
public import BetaRoot1_5
public import BetaRoot1_6
public import BetaRoot1_7
public import BetaRoot1_8
public import BetaRoot2_0
public import BetaRoot2_1
public import BetaRoot2_2
public import BetaRoot2_3
public import BetaRoot2_4
public import BetaRoot2_5
public import BetaRoot2_6
public import BetaRoot2_7
public import BetaRoot2_8
public import BetaRoot2_9
public import BetaPool0_1
public import BetaPool0_2
public import BetaPool0_3
public import BetaPool0_4
public import BetaPool0_5
public import BetaPool1_1
public import BetaPool1_2
public import BetaPool1_3
public import BetaPool2_1
public import BetaPool2_2
public import BetaPool2_3

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 15000
set_option maxHeartbeats 0

private theorem atRange {n : Nat} {f : Nat→Bool}
    (h : (List.range n).all f=true) {j:Nat} (hj:j<n) : f j=true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem cardinalAll (r k : Nat) (hr:r<3) (hk:k<8+r) :
    cardRefs r k=cRefs r k ∧
      ev arRef (some (bankNodeIds[r]!)[k]!) (cRefs r k)=some (dID r k) := by
  have e : r=0∨r=1∨r=2 := by omega
  rcases e with rfl|rfl|rfl
  · have e : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨cardPoly_0_0,cardAt_0_0⟩
    · exact ⟨cardPoly_0_1,cardAt_0_1⟩
    · exact ⟨cardPoly_0_2,cardAt_0_2⟩
    · exact ⟨cardPoly_0_3,cardAt_0_3⟩
    · exact ⟨cardPoly_0_4,cardAt_0_4⟩
    · exact ⟨cardPoly_0_5,cardAt_0_5⟩
    · exact ⟨cardPoly_0_6,cardAt_0_6⟩
    · exact ⟨cardPoly_0_7,cardAt_0_7⟩
  · have e : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨cardPoly_1_0,cardAt_1_0⟩
    · exact ⟨cardPoly_1_1,cardAt_1_1⟩
    · exact ⟨cardPoly_1_2,cardAt_1_2⟩
    · exact ⟨cardPoly_1_3,cardAt_1_3⟩
    · exact ⟨cardPoly_1_4,cardAt_1_4⟩
    · exact ⟨cardPoly_1_5,cardAt_1_5⟩
    · exact ⟨cardPoly_1_6,cardAt_1_6⟩
    · exact ⟨cardPoly_1_7,cardAt_1_7⟩
    · exact ⟨cardPoly_1_8,cardAt_1_8⟩
  · have e : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨cardPoly_2_0,cardAt_2_0⟩
    · exact ⟨cardPoly_2_1,cardAt_2_1⟩
    · exact ⟨cardPoly_2_2,cardAt_2_2⟩
    · exact ⟨cardPoly_2_3,cardAt_2_3⟩
    · exact ⟨cardPoly_2_4,cardAt_2_4⟩
    · exact ⟨cardPoly_2_5,cardAt_2_5⟩
    · exact ⟨cardPoly_2_6,cardAt_2_6⟩
    · exact ⟨cardPoly_2_7,cardAt_2_7⟩
    · exact ⟨cardPoly_2_8,cardAt_2_8⟩
    · exact ⟨cardPoly_2_9,cardAt_2_9⟩

private theorem pool_0_1 (k : Nat) (hk:k<8) :
    rootedBetaPool 0 1 k=some (wID 0 1 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_0_1_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_0_1_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-6) pool_0_1_6 (by omega))
  rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
  exact h

private theorem pool_0_2 (k : Nat) (hk:k<8) :
    rootedBetaPool 0 2 k=some (wID 0 2 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_0_2_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_0_2_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-6) pool_0_2_6 (by omega))
  rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
  exact h

private theorem pool_0_3 (k : Nat) (hk:k<8) :
    rootedBetaPool 0 3 k=some (wID 0 3 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_0_3_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_0_3_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-6) pool_0_3_6 (by omega))
  rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
  exact h

private theorem pool_0_4 (k : Nat) (hk:k<8) :
    rootedBetaPool 0 4 k=some (wID 0 4 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_0_4_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_0_4_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-6) pool_0_4_6 (by omega))
  rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
  exact h

private theorem pool_0_5 (k : Nat) (hk:k<8) :
    rootedBetaPool 0 5 k=some (wID 0 5 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_0_5_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_0_5_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-6) pool_0_5_6 (by omega))
  rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
  exact h

private theorem pool_1_1 (k : Nat) (hk:k<9) :
    rootedBetaPool 1 1 k=some (wID 1 1 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_1_1_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_1_1_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-6) pool_1_1_6 (by omega))
  rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
  exact h

private theorem pool_1_2 (k : Nat) (hk:k<9) :
    rootedBetaPool 1 2 k=some (wID 1 2 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_1_2_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_1_2_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-6) pool_1_2_6 (by omega))
  rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
  exact h

private theorem pool_1_3 (k : Nat) (hk:k<9) :
    rootedBetaPool 1 3 k=some (wID 1 3 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_1_3_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_1_3_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-6) pool_1_3_6 (by omega))
  rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
  exact h

private theorem pool_2_1 (k : Nat) (hk:k<10) :
    rootedBetaPool 2 1 k=some (wID 2 1 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_2_1_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_2_1_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  by_cases h6 : k<9
  · have h := of_decide_eq_true (atRange (j:=k-6) pool_2_1_6 (by omega))
    rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-9) pool_2_1_9 (by omega))
  rw [Nat.add_sub_of_le (by omega : 9≤k)] at h
  exact h

private theorem pool_2_2 (k : Nat) (hk:k<10) :
    rootedBetaPool 2 2 k=some (wID 2 2 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_2_2_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_2_2_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  by_cases h6 : k<9
  · have h := of_decide_eq_true (atRange (j:=k-6) pool_2_2_6 (by omega))
    rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-9) pool_2_2_9 (by omega))
  rw [Nat.add_sub_of_le (by omega : 9≤k)] at h
  exact h

private theorem pool_2_3 (k : Nat) (hk:k<10) :
    rootedBetaPool 2 3 k=some (wID 2 3 k) := by
  by_cases h0 : k<3
  · have h := of_decide_eq_true (atRange pool_2_3_0 h0)
    simpa only [Nat.zero_add] using h
  by_cases h3 : k<6
  · have h := of_decide_eq_true (atRange (j:=k-3) pool_2_3_3 (by omega))
    rw [Nat.add_sub_of_le (by omega : 3≤k)] at h
    exact h
  by_cases h6 : k<9
  · have h := of_decide_eq_true (atRange (j:=k-6) pool_2_3_6 (by omega))
    rw [Nat.add_sub_of_le (by omega : 6≤k)] at h
    exact h
  have h := of_decide_eq_true (atRange (j:=k-9) pool_2_3_9 (by omega))
  rw [Nat.add_sub_of_le (by omega : 9≤k)] at h
  exact h


theorem pooledAll (r m k : Nat) (hr:r<3) (hm:1≤m)
    (hm':m≤(if r=0 then 5 else 3)) (hk:k<8+r) :
    rootedBetaPool r m k=some (wID r m k) := by
  have e : r=0∨r=1∨r=2 := by omega
  rcases e with rfl|rfl|rfl
  · have f : m=1∨m=2∨m=3∨m=4∨m=5 := by simp at hm'; omega
    rcases f with rfl|rfl|rfl|rfl|rfl
    · exact pool_0_1 k (by omega)
    · exact pool_0_2 k (by omega)
    · exact pool_0_3 k (by omega)
    · exact pool_0_4 k (by omega)
    · exact pool_0_5 k (by omega)
  · have f : m=1∨m=2∨m=3 := by simp at hm'; omega
    rcases f with rfl|rfl|rfl
    · exact pool_1_1 k (by omega)
    · exact pool_1_2 k (by omega)
    · exact pool_1_3 k (by omega)
  · have f : m=1∨m=2∨m=3 := by simp at hm'; omega
    rcases f with rfl|rfl|rfl
    · exact pool_2_1 k (by omega)
    · exact pool_2_2 k (by omega)
    · exact pool_2_3 k (by omega)

#print axioms cardinalAll
#print axioms pooledAll
end ERKPhysical.BetaTables
