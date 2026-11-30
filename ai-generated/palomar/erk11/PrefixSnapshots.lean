module

public import PrefixRankCode
import all Init.Data.Array.Basic
import all Init.Data.Array.Range

@[expose] public section

namespace ERKPhysical.PrefixRank
set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Fixed interval snapshots: the final state can exist only when each
one of the eight literal unpermuted calls has accepted its pivot. -/
def snapshot : Nat→Option Mat
  | 0=>some initial
  | k+1=> do
    let a ← snapshot k
    let (_,b) ← eliminationStep a k
    pure b

theorem last_snapshot_ok : (snapshot 8).isSome=true := by decide +kernel

private theorem none_after (k m : Nat) (hkm : k≤m) (hk : snapshot k=none) :
    snapshot m=none := by
  induction m with
  | zero=>
    have h : k=0 := by omega
    simpa only [h] using hk
  | succ m ih =>
    by_cases eq : k=m+1
    · simpa only [eq] using hk
    · have q:k≤m := by omega
      change (do let a ← snapshot m
                 let (_,b) ← eliminationStep a m
                 pure b)=none
      rw [ih q]
      rfl

theorem snapshot_exists (k : Nat) (hk : k≤8) : ∃ a,snapshot k=some a := by
  cases e : snapshot k with
  | some a=> exact ⟨a,rfl⟩
  | none=>
    have h:=none_after k 8 hk e
    have u:=last_snapshot_ok
    rw [h] at u
    cases u

#print axioms last_snapshot_ok
#print axioms snapshot_exists
end ERKPhysical.PrefixRank

