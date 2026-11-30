module

public import Mathlib.Data.Fintype.Fin
public import CardRef00
public import CardRef01
public import CardRef02
public import CardRef03
public import CardRef04
public import CardRef05
public import CardRef06
public import CardRef07
public import CardRef08
public import CardRef09

@[expose] public section
namespace ERKPhysical.Cards
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem allWeights (i : Fin 10) : weight arRef nodeRef i.val=some (wIds[i.val]!) := by
  obtain ⟨i,hi⟩:=i;change weight arRef nodeRef i=some (wIds[i]!)
  by_cases h : i=0
  · subst i;exact wref0
  by_cases h : i=1
  · subst i;exact wref1
  by_cases h : i=2
  · subst i;exact wref2
  by_cases h : i=3
  · subst i;exact wref3
  by_cases h : i=4
  · subst i;exact wref4
  by_cases h : i=5
  · subst i;exact wref5
  by_cases h : i=6
  · subst i;exact wref6
  by_cases h : i=7
  · subst i;exact wref7
  by_cases h : i=8
  · subst i;exact wref8
  have h : i=9 := by omega
  subst i;exact wref9
def ixDrop (i : Fin 10) := leaveOut (List.finRange 10) i.val
theorem indexFacts : (∀ i : Fin 10,(ixDrop i).Nodup ∧ (ixDrop i).toFinset=Finset.univ.erase i ∧ (ixDrop i).length=9) := by decide +kernel
theorem indexList : (List.finRange 10).map (fun i=>nodeIds[i.val]!)=nodeIds := by decide +kernel
def nodeAddr (i : Fin 10) := nodeIds[i.val]!
theorem node_bounds : (∀ i : Fin 10,nodeAddr i<nRegs) ∧
    (∀ i j : Fin 10,i≠j→(dbox (nodeAddr i)).hi<(dbox (nodeAddr j)).lo ∨ (dbox (nodeAddr j)).hi<(dbox (nodeAddr i)).lo) := by decide +kernel
theorem split_ops : addOK 4938 4937 3845=true ∧ addOK 4939 4937 3844=true ∧
    negOK 3845 3844=true ∧ mulOK 4937 125 4902=true ∧ getQ 1 2=some 125 := by decide +kernel
end ERKPhysical.Cards
