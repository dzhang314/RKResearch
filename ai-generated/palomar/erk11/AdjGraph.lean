module

public import AdjColumn00
public import AdjColumn01
public import AdjColumn02
public import AdjColumn03
public import AdjColumn04
public import AdjColumn05
public import AdjColumn06
public import AdjColumn07
public import AdjColumn08
public import AdjColumn09
public import AdjColumn10
public import AdjColumn11
public import AdjColumn12
public import AdjColumn13
public import AdjColumn14
public import AdjColumn15

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjColumns (i : Nat) (hi : i<16) : adjColumn i ∧ sourceGate i := by
  by_cases h0 : i=0
  · subst i;exact adjData0
  by_cases h1 : i=1
  · subst i;exact adjData1
  by_cases h2 : i=2
  · subst i;exact adjData2
  by_cases h3 : i=3
  · subst i;exact adjData3
  by_cases h4 : i=4
  · subst i;exact adjData4
  by_cases h5 : i=5
  · subst i;exact adjData5
  by_cases h6 : i=6
  · subst i;exact adjData6
  by_cases h7 : i=7
  · subst i;exact adjData7
  by_cases h8 : i=8
  · subst i;exact adjData8
  by_cases h9 : i=9
  · subst i;exact adjData9
  by_cases h10 : i=10
  · subst i;exact adjData10
  by_cases h11 : i=11
  · subst i;exact adjData11
  by_cases h12 : i=12
  · subst i;exact adjData12
  by_cases h13 : i=13
  · subst i;exact adjData13
  by_cases h14 : i=14
  · subst i;exact adjData14
  have h : i=15 := by omega
  subst i;exact adjData15
theorem finalWeightGates :
    invOK bInv (idsB[16]!)=true ∧ noZero (idsB[16]!)=true ∧
    negOK bNegSum (bParts[16]!)=true ∧ addOK (idsB[16]!) oneId bNegSum=true ∧
    bParts[0]! = zeroId ∧ (List.finRange 16).all (fun i=>addOK (bParts[i.val+1]!) (bParts[i.val]!) (idsB[i.val]!))=true ∧
    pids[16]! = zeroId := by decide +kernel
#print axioms adjColumns
end ERKPhysical
