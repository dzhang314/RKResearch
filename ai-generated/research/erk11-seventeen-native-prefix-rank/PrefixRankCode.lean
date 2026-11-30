module

public import PhGuardBase
public import Endpoint
import all Init.Data.Array.Basic
import all Init.Data.Array.Range

@[expose] public section

namespace ERKPhysical.PrefixRank
open ERKShort ERKEndpoint
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Read only the actual first eight rows of the unchanged source program. -/
def aBox (i j : Nat) : Box :=
  if j<i then dbox ((idsA[i]!)[j]!) else zeroB

def adv (xs : Array Box) (i : Nat) : Box :=
  (List.range i).foldl (fun b j => b.add ((aBox i j).mul xs[j]!)) zeroB

/-- Normalized derivative, in the actual order of a Butcher graft. The
fresh factor for the branch is its size times its actual strict advance. -/
def ct : Tree→Array Box
  | .leaf => Array.replicate 8 oneB
  | .graft a b =>
    let u:=ct a
    let v:=ct b
    let k:=Box.literal (b.order:Int) 1
    (Array.range 8).map (fun i => u[i]!.mul (k.mul (adv v i)))

def chain : Nat→Tree
  | 0 => .leaf
  | n+1 => .graft .leaf (chain n)
def sampleLabels : List Nat := [0,1,3,7,16,11,2,5]
def samples : Array Tree := #[
  chain 0,chain 1,chain 2,chain 3,chain 4,
  .graft (chain 1) (chain 2), .graft (chain 1) (chain 0),
  .graft (chain 1) (chain 1)
]
abbrev Mat := Array (Array Box)
def initial : Mat := samples.map ct

def eliminationStep (a : Mat) (k : Nat) : Option (Box×Mat) := do
  let pivot := (a[k]!)[k]!
  let inv ← pivot.inv?
  let shifted := (Array.range 8).map fun i =>
    if i≤k then a[i]! else
      let scale := ((a[i]!)[k]!).mul inv
      (Array.range 8).map fun j =>
        if j<k then (a[i]!)[j]! else if j=k then zeroB
        else ((a[i]!)[j]!).sub (scale.mul ((a[k]!)[j]!))
  pure (pivot,shifted)

def elimination (a : Mat) : Option (Array Box×Mat) :=
  (List.range 8).foldl (fun carry k => do
    let (pivs,m) ← carry
    let (p,n) ← eliminationStep m k
    pure (pivs.push p,n)) (some (#[],a))

/-- Return 1 for a separated positive enclosure, -1 for negative, 0 otherwise. -/
def sign (b : Box) : Int := if b.lo>0 then 1 else if b.hi<0 then -1 else 0
def pivotSigns := (elimination initial).map (fun (ps,_)=>ps.toList.map sign)

theorem eightSeparatedPivots : pivotSigns=some [1,1,1,1,1,1,-1,1] := by decide +kernel

theorem firstEightAddressBounds : (List.range 8).all (fun i => (List.range i).all
    (fun j => decide ((idsA[i]!)[j]!<nRegs)))=true := by decide +kernel

#print axioms eightSeparatedPivots
#print axioms firstEightAddressBounds

theorem paidSampleSizes :
  samples.toList.map Tree.order=[1,2,3,4,5,5,3,4] := by decide +kernel

#print axioms paidSampleSizes
end ERKPhysical.PrefixRank

