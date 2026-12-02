module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

def PaidMember (xs : List Role) (g : Role) : Prop := g∈xs

theorem member_paid (xs : List Role) (paid : xs.all casePaid=true) (g : Role)
    (h : PaidMember xs g) : casePaid g=true := List.all_eq_true.mp paid g h

theorem low_members (n : Nat) (xs : List Role) (paid : xs.all casePaid=true)
    (h : LowAt (PaidMember xs) n) : LowAt (fun g=>casePaid g=true) n := by
  intro a
  obtain ⟨hf,hp,hs⟩ := h a
  exact ⟨fun i=>member_paid _ paid _ (hf i),
    fun b i e=>⟨member_paid _ paid _ (hp b i e).1,member_paid _ paid _ (hp b i e).2⟩,
    member_paid _ paid _ hs⟩

theorem mid_members (i j : Nat) (xs : List Role) (paid : xs.all casePaid=true)
    (h : MidAt (PaidMember xs) i j) : MidAt (fun g=>casePaid g=true) i j := by
  intro a b
  obtain ⟨hs,ht⟩ := h a b
  exact ⟨fun e k=>member_paid _ paid _ (hs e k),
    fun e=>⟨fun k=>member_paid _ paid _ ((ht e).1 k),fun t=>member_paid _ paid _ ((ht e).2 t)⟩⟩

theorem back_members (n k : Nat) (xs : List Role) (paid : xs.all casePaid=true)
    (h : BackAt (PaidMember xs) n k) : BackAt (fun g=>casePaid g=true) n k := by
  intro a t
  obtain ⟨hs,ht⟩ := h a t
  exact ⟨fun i=>member_paid _ paid _ (hs i),fun b i=>member_paid _ paid _ (ht b i)⟩

end RKResearch.Certified.SDIRK9Graded
