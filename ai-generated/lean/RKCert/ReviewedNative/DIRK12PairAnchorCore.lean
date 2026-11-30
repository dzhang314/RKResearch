module

public import Init

/-! Core finite mask proof for six possible one-label optional collapses.
A star is one extra-clock collision with its marked anchor. A parallel
mask is a collision between two extra clocks. Every event uses three slots. -/

@[expose] public section

namespace RKResearch.Certified.DIRK12PairAnchorCore

def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def star (q i : Nat) : Nat :=
  pairs.zipIdx.foldl (fun sum (p,j) =>
     if p.1 == i || p.2 == i then sum + 2^(6*q+j) else sum) 0

def parallel (j : Nat) : Nat :=
  2^j + 2^(j+6) + 2^(j+12)

def losses : List (Nat × Nat) :=
  ((List.range 3).flatMap (fun q => (List.range 4).map (fun i => (star q i, 2^i)))) ++
  ((List.range 6).map (fun j => (parallel j,0)))

def count (width a : Nat) : Nat :=
  ((List.range width).filter (fun i => a.testBit i)).length

def full : Nat := 2^18-1

def check : Nat → List (Nat × Nat) → Nat → Nat → Bool
  | 0,_,used,owners => (used != full) || decide (count 4 owners ≤ 1)
  | n+1,rows,used,owners =>
     rows.zipIdx.all (fun (r,i) =>
       if (used &&& r.1)==0 then check n (rows.drop (i+1)) (used ||| r.1) (owners ||| r.2)
       else true)

theorem exactly_three_slots : losses.all (fun v => count 18 v.1 == 3) = true := by decide
theorem full_cover_leaves_three_unstarred : check 6 losses 0 0 = true := by decide

end RKResearch.Certified.DIRK12PairAnchorCore
