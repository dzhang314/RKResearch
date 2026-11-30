module

public import Init

@[expose] public section

namespace RKResearch.ERK12NineteenLargeRaw

theorem originalRawCount (z e live : Nat)
    (hq : z=11+e) (hw : z+live=19) (hl : 8≤live) :
    z=11 ∧ e=0 ∧ live=8 := by omega

theorem rawLabelPressure (z rawActors activeLabels silent : Nat)
    (hz : z=11) (hh : rawActors+silent=z)
    (hs : 2≤silent) (hhc : activeLabels≤rawActors) :
    activeLabels≤9 ∧ (activeLabels=9 → silent=2 ∧ rawActors=9) := by omega

theorem fixedLivingCount (live clocks off : Nat)
    (hl : live=8) (hc : clocks+1=live) (ho : off+1=clocks) :
    off=6 := by omega

theorem bothPeersLate (l s : Nat) (hl : l=8) (hs : s≤6) :
    2≤l-s := by omega

theorem quarticGrade (f3 f4 f5 : Nat)
    (h3 : f3=2) (h4 : f3+2≤f4) (h5 : f5=5) (hg : f4<f5) :
    f4=4 := by omega

theorem mixedSquarePay : 2+4+4+1≤11 ∧ 2+3+6≤11 ∧ 7+4≤11 := by decide

#print axioms originalRawCount
#print axioms rawLabelPressure
#print axioms fixedLivingCount
#print axioms bothPeersLate
#print axioms quarticGrade
#print axioms mixedSquarePay

end RKResearch.ERK12NineteenLargeRaw
