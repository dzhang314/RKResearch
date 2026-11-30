module

/-! Strictly live field residues for both previously published ordinary constructions. -/@[expose] public section
namespace RKResearch.ERK11Dormant8StrictLiveWitnessArithmetic

theorem newLeftPlace :
    ((3 : Int)%37) ≠ 0 ∧ ((7 : Int)%37) ≠ 0 ∧
    ((35*0-16*36 : Int)%37)=16 ∧ ((28-7 : Int)%37)=21 ∧
    (((27-8)*11-13^2 : Int)%37)=3 := by decide

theorem retainedRightPlace :
    ((20 : Int)%29) ≠ 0 ∧ ((14 : Int)%29) ≠ 0 ∧
    ((20*24-22*2 : Int)%29)=1 ∧ ((24-3 : Int)%29)=21 ∧
    (((6-15)*11-19^2 : Int)%29)=4 := by decide

end RKResearch.ERK11Dormant8StrictLiveWitnessArithmetic
#print axioms RKResearch.ERK11Dormant8StrictLiveWitnessArithmetic.newLeftPlace
#print axioms RKResearch.ERK11Dormant8StrictLiveWitnessArithmetic.retainedRightPlace
