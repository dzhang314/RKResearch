module

public import Init

@[expose] public section

namespace RKResearch.ERK12FoldedHighPure

theorem neutralOutput (b x y : Int) : b*x+(-b)*y = b*(x-y) := by
  rw [Int.neg_mul, Int.mul_sub]
  omega

theorem differenceKernel (x y : Int) : x-y=0 ↔ x=y := by omega

theorem transportedClock (a x y : Int) :
    a*x-a*y=a*(x-y) := by rw [Int.mul_sub]

theorem foldedRanks (f5 f6 oldWidth kernel : Nat)
    (h5 : f5=5) (h6 : f6=8) (hw : oldWidth=19) (hk : kernel=1) :
    f5=5 ∧ f6-kernel=7 ∧ oldWidth-kernel=18 := by omega

theorem visibleBudget (r k g eps z : Nat)
    (hr : 1≤r) (hkr : k+r=5) (hg : r+g≤4)
    (he : eps≤1) (hz : z=k+g+eps) :
    z≤2*k ∧ 18-z-6≥4 := by omega

theorem foldedRefund (r k removed : Nat) (hr : k+r=5)
    (hm : removed≤k) :
    (12-removed)-(k-removed)-1=6+r := by omega

theorem rawCount (z e l : Nat)
    (he : e≤1) (hz : z=10+e) (hl : z+l=18) (hne : l≠7) :
    z=10 ∧ e=0 ∧ l=8 := by omega

#print axioms neutralOutput
#print axioms differenceKernel
#print axioms transportedClock
#print axioms foldedRanks
#print axioms visibleBudget
#print axioms foldedRefund
#print axioms rawCount

end RKResearch.ERK12FoldedHighPure
