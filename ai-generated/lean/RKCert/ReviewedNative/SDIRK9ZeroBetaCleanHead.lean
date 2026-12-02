module

public import Init

/-! Small arithmetic controls for a genuine sole-remaining-stage support cut. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ZeroBetaCleanHead

def rowCount (k j : Nat) : Nat :=
  if j=0 ∨ j=7 ∨ j=k then 1 else 2
def offCount (l k j : Nat) : Nat := if l≤j ∧ j<k then 1 else 0
def visible (l k j : Nat) : Nat :=
  ((List.range 8).map (fun f => if f<j then 0 else
    (if 6-j≤7-f then rowCount k f-offCount l k f else 0) +
    (if 6-j≤6-f then offCount l k f else 0))).sum
def audit (l k j : Nat) : Bool :=
  if 0<l ∧ l≤j ∧ j<k ∧ k≤6 then visible l k j == 3 else true
theorem allBlocks : (List.range 7).all (fun l => (List.range 7).all (fun k => (List.range 7).all (fun j => audit l k j))) = true := by decide
theorem third383 : (184*110*362)%383 = (90 : Nat) ∧ (90 : Nat) ≠ 0 ∧ (217 : Nat) ≠ 0 ∧ (201 : Nat) ≠ 7 := by decide
theorem third1151 : (546*483*937)%1151 = (180 : Nat) ∧ (180 : Nat) ≠ 0 ∧ (658 : Nat) ≠ 0 ∧ (93 : Nat) ≠ 11 := by decide
end RKCert.Portable.SDIRK9ZeroBetaCleanHead
end
