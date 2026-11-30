module

public import Init

@[expose] public section
namespace RKResearch.ERK10TwoZeroSingleDirtyOneInterior
private def valR (m w x : Nat) (q : List Nat) : Nat :=
  q.foldl (fun v a => if a==w then v else (v*(x+m-a))%m) 1
private def marks (m inv2 : Nat) (q : List Nat) : List Nat :=
  q.map (fun w => (valR m w w q+4*valR m w (((1+w)*inv2)%m) q)%m)
private def mulAll (m : Nat) (q : List Nat) : Nat :=
  q.foldl (fun x y => (x*y)%m) 1
theorem four227 : marks 227 114 [24,51,177,204] = [133,50,167,218] := by rfl
theorem four251 : marks 251 126 [15,94,158,237] = [236,75,108,209] := by rfl
theorem norm227 : mulAll 227 (marks 227 114 [24,51,177,204]) = 87 := by rfl
theorem norm251 : mulAll 251 (marks 251 126 [15,94,158,237]) = 170 := by rfl
end RKResearch.ERK10TwoZeroSingleDirtyOneInterior
#print axioms RKResearch.ERK10TwoZeroSingleDirtyOneInterior.four227
#print axioms RKResearch.ERK10TwoZeroSingleDirtyOneInterior.four251
#print axioms RKResearch.ERK10TwoZeroSingleDirtyOneInterior.norm227
#print axioms RKResearch.ERK10TwoZeroSingleDirtyOneInterior.norm251
