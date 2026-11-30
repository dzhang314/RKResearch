module

public import Init

/-! Full symmetric finite-place product for the seven-label doubling obstruction. -/

@[expose] public section
namespace RKResearch.ERK10SingleGhostThreeLabelExit
private def rs : List Nat := [15,94,158,237]
private def labels (p : Nat) : List Nat := [0,1,(126*p)%251]++rs
private def mark (p : Nat) : Nat :=
  (labels p).foldl (fun n x =>
    if x==1 then n else
      (labels p).foldl (fun m b => (m * (2*x+501-b))%251) n) 1
theorem fourMarks : rs.map mark = [8,204,247,172] := by rfl
theorem fullOrbit : rs.foldl (fun n p => (n*mark p)%251) 1 = 158 := by rfl
end RKResearch.ERK10SingleGhostThreeLabelExit
#print axioms RKResearch.ERK10SingleGhostThreeLabelExit.fourMarks
#print axioms RKResearch.ERK10SingleGhostThreeLabelExit.fullOrbit
