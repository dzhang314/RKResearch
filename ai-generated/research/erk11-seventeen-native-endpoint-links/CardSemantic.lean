module

public import CardCode
public import RefSound
public import Mathlib.Data.List.Forall2

@[expose] public section
namespace ERKPhysical.Cards
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
abbrev RList := List.Forall₂ Represents
private theorem secondRep {a x b y c d} (hx : Represents a x) (hz : Represents b y) (hs : RList c d) :
    RList (second arRef a b c) (second arReal x y d) := by
  induction hs generalizing b y with
  | nil=>exact .cons hz .nil
  | cons h t ih=>exact .cons (add_rep hz (neg_rep (mul_rep hx h))) (ih h)
private theorem addRootRep {a x c d} (h : Represents a x) (rs : RList c d) :
    RList (addRoot arRef a c) (addRoot arReal x d) := by
  cases rs with
  | nil=>exact .nil
  | cons hd t=>exact .cons (mul_rep (neg_rep h) hd) (secondRep h hd t)
private theorem foldRep {n m : List _} (h : RList n m) {c d} (g : RList c d) :
    RList (n.foldl (fun p x => addRoot arRef x p) c) (m.foldl (fun p x=>addRoot arReal x p) d) := by
  induction h generalizing c d with
  | nil=>exact g
  | cons h t ih=>exact ih (addRootRep h g)
theorem polyRep {x y} (h : RList x y) : RList (poly arRef x) (poly arReal y) :=
  foldRep h (.cons (literal_rep 1 1) .nil)
theorem evRep {x y n m} (h : Represents x y) (r : RList n m) :
    Represents (ev arRef x n) (ev arReal y m) := by
  induction r with
  | nil=>change Represents (arRef.lit 0 1) (arReal.lit 0 1);exact literal_rep 0 1
  | cons hg _ ih=>exact add_rep hg (mul_rep h ih)
theorem bmRep {x y n m} (h : Represents x y) (j : Nat) (r : RList n m) :
    Represents (bm arRef x j n) (bm arReal y j m) := by
  induction r generalizing x y j with
  | nil=>exact h
  | cons hg _ ih=>exact ih (add_rep h (mul_rep hg (literal_rep 1 _))) (j+1)
theorem dataRep (x : List Nat) : RList (x.map some) (x.map v) := by
  induction x with
  | nil=>exact .nil
  | cons a s ih=>exact .cons (immediate a) ih
theorem weightRep (n : List Nat) (i : Nat) (hi : i<n.length) :
    Represents (weight arRef (n.map some) i) (weight arReal (n.map v) i) := by
  have h : RList (leaveOut (n.map some) i) (leaveOut (n.map v) i) := by
    simpa [leaveOut] using dataRep (leaveOut n i)
  have h0 : Represents ((n.map some)[i]!) ((n.map v)[i]!) := by
    simpa [getElem!_pos,hi] using immediate (n[i])
  exact mul_rep (inv_rep (evRep h0 (polyRep h))) (bmRep (literal_rep 0 1) 0 (polyRep h))
end ERKPhysical.Cards
