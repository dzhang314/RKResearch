module

public import LiteralCore

@[expose] public section
namespace ERK12Native.RawFold
open Lean.Grind

def filtered (xs : List Nat) (label : Nat→Nat) (r : RawRow) (k : Nat) : List Pair :=
  xs.filterMap fun j=>if label j=k then some (r.terms[j]?.getD zpair) else none

def foldedRead (xs : List Nat) (label : Nat→Nat) (r : RawRow) (k : Nat) : Reading :=
  (⟨filtered xs label r k,r.den⟩:RawRow).summed

theorem foldedRead_value {K : Type u} [Field K] (v s : K)
    (xs : List Nat) (label : Nat→Nat) (r : RawRow) (k : Nat) :
    (foldedRead xs label r k).value v s =
    (xs.map fun j=>if label j=k then r.entry v s j else 0).sum := by
  unfold foldedRead
  rw [row_sum_map]
  unfold filtered
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.filterMap_cons,List.map_cons,List.sum_cons]
    by_cases h : label j=k
    · simp only [h,ite_true,List.map_cons,List.sum_cons,ih,RawRow.entry]
    · simp only [h,ite_false,ih,AddCommMonoid.zero_add]

end ERK12Native.RawFold

#print axioms ERK12Native.RawFold.foldedRead_value
