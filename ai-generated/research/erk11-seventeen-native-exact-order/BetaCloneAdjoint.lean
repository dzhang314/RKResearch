
module

public import BetaWeightedClones
public import NativeOriginalWindow14
public import BetaSecondaryEta
public import BetaEtaGuards
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Donor Finset ERKEndpoint
open scoped Matrix
set_option maxRecDepth 19000
set_option maxHeartbeats 160000

theorem xWeightedAdvance (m : Nat) (hm:1≤m) (hm2:m≤2) (t : Tree) :
    qβ 1 m ⬝ᵥ allProfile (.graft .leaf t)=
      (t.order:ℝ)*(qβ 0 (m+1) ⬝ᵥ allProfile t) := by
  have hEta : etaRead 0*alphaβ 0 m=qβ 0 (m+1) 13 := by
    have hs : m=1∨m=2 := by omega
    rcases hs with rfl|rfl
    · exact literalEtaX1
    · exact literalEtaX2
  have h := literalCloneUpdate 0 m hm (by omega) (allProfile (.graft .leaf t))
  change qβ 1 m ⬝ᵥ allProfile (.graft .leaf t)=
    (qβ 0 m ⬝ᵥ allProfile (.graft .leaf t))+alphaβ 0 m*(deltaβ 0 ⬝ᵥ allProfile (.graft .leaf t)) at h
  rw [h,baseFirstThreeAdvance m hm (by omega),deltaAdvancePhysical,←theta_literal]
  linear_combination ((t.order:ℝ)*(theta ⬝ᵥ allProfile t))*hEta

theorem xSecondMassIsAlpha : qβ 1 2 14=alphaβ 0 2 := by
  change v (((BIDs[1]!)[1]!)[14]!) = v (wID 1 2 8)
  rw [secondFreshXAddress]

theorem yWeightedAdvance (t : Tree) :
    qβ 2 1 ⬝ᵥ allProfile (.graft .leaf t)=
      (t.order:ℝ)*(qβ 1 2 ⬝ᵥ allProfile t) := by
  have hu := literalCloneUpdate 1 1 (by decide) (by decide) (allProfile (.graft .leaf t))
  change qβ 2 1 ⬝ᵥ allProfile (.graft .leaf t)=
    (qβ 1 1 ⬝ᵥ allProfile (.graft .leaf t))+alphaβ 1 1*(deltaβ 1 ⬝ᵥ allProfile (.graft .leaf t)) at hu
  have ho := literalCloneUpdate 0 2 (by decide) (by decide) (allProfile t)
  change qβ 1 2 ⬝ᵥ allProfile t=(qβ 0 2 ⬝ᵥ allProfile t)+alphaβ 0 2*(deltaβ 0 ⬝ᵥ allProfile t) at ho
  have eta : etaRead 1*alphaβ 1 1=alphaβ 0 2 := literalEtaY1.trans xSecondMassIsAlpha
  rw [hu,xWeightedAdvance 1 (by decide) (by decide),deltaAdvancePhysical,←delta_x,ho]
  linear_combination ((t.order:ℝ)*(deltaβ 0 ⬝ᵥ allProfile t))*eta

#print axioms xWeightedAdvance
#print axioms yWeightedAdvance
end ERKPhysical.BetaTables

