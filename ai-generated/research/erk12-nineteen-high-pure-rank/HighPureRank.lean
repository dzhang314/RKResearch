module

public import Init

@[expose] public section

namespace RKResearch.ERK12NineteenHighPure

theorem initialRanks (f5 f6 backward : Nat)
    (h5 : 5 ≤ f5) (hg : f5+1 ≤ f6) (hb : 4 ≤ backward)
    (hw : 7+f6+backward ≤ 19) :
    5 ≤ f5 ∧ f5 ≤ 7 ∧ f6 ≤ 8 ∧ backward ≤ 12-f6 := by omega

theorem finalRanks (f5 f6 : Nat)
    (h5 : 5 ≤ f5) (hg : f5+1 ≤ f6) (h6 : f6 ≤ 8)
    (hexit : 6 ≤ f5 → f6 ≠ 8) :
    (f5=5 ∧ (f6=6 ∨ f6=7 ∨ f6=8)) ∨ (f5=6 ∧ f6=7) := by omega

theorem paidLate (n : Nat) (hn : n ≤ 4) : 6+n ≤ 11 := by omega

theorem sharpBackward (f6 backward prev : Nat)
    (hf : f6=8) (hb : 4 ≤ backward) (hp : 3 ≤ prev)
    (hg : prev+1 ≤ backward) (hw : 7+f6+backward ≤ 19) :
    backward=4 ∧ prev=3 := by omega

theorem visibleStable (k kNext drift spill : Nat)
    (h : 2+k = kNext+drift+spill) (hk : k ≤ kNext)
    (hd : 1 ≤ drift) (hs : 1 ≤ spill) :
    kNext=k ∧ drift=1 ∧ spill=1 := by omega

theorem visibleCount (k r g e z : Nat)
    (hr : k+r=6) (h1 : 1 ≤ r) (hg : g+r ≤ 4)
    (he : e ≤ 1) (hz : z=k+g+e) :
    z ≤ 2*k-1 ∧ z ≤ 9 := by omega

theorem rawFinalCount (z e live : Nat)
    (hz : z=11+e) (he : e≤1) (ht : z+live=19)
    (hne : live≠7) :
    z=11 ∧ e=0 ∧ live=8 := by omega

theorem cutRefund (r k m : Nat) (hk : k+r=6) (hm : m≤k) :
    (13-m)-(k-m)-1=6+r := by omega

theorem longCentral (r t events : Nat) (ht : t=5) (hm : r+3≤events) :
    r+4-t < events ∧ r+5-t < events := by omega

theorem twoCompletions (r marks total : Nat)
    (hr : 4≤r) (hm : marks+r≤7) (ht : 6+r≤total) :
    5+marks+2≤total := by omega

#print axioms finalRanks
#print axioms sharpBackward
#print axioms visibleStable
#print axioms visibleCount
#print axioms rawFinalCount
#print axioms cutRefund
#print axioms longCentral
#print axioms twoCompletions

end RKResearch.ERK12NineteenHighPure
