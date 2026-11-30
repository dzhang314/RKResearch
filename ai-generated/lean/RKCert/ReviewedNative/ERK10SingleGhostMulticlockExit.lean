module

public import Init

/-! Bezout receipt for the two degree-preserved terminal quartics at 103.
The field construction, stage transfer, and admissible division are in the note. -/

@[expose] public section
namespace RKResearch.ERK10SingleGhostMulticlockExit

private def knotA : List Nat := [23,46,66,45,4]
private def knotB : List Nat := [41,71,30,27,94]
private def cofA : List Nat := [6,0,27,20]
private def cofB : List Nat := [67,33,70,89]
private def idx : List Nat → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::l, n+1 => idx l n
private def coef (x y : List Nat) (k : Nat) : Nat :=
  (List.range (k+1)).foldl (fun v i => v + idx x i * idx y (k-i)) 0
private def total (i : Nat) : Nat := (coef knotA cofA i + coef knotB cofB i) % 103

theorem bezout103 : (List.range 8).map total = [1,0,0,0,0,0,0,0] := by rfl

end RKResearch.ERK10SingleGhostMulticlockExit

#print axioms RKResearch.ERK10SingleGhostMulticlockExit.bezout103
