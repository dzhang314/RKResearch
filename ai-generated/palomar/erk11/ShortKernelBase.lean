module

public import ShortData
public import ShortProgram

@[expose] public section
namespace ERKShort
def U : Int := (2:Nat)^192
def rad : Int := (2:Nat)^102
structure Box where
  lo : Int
  hi : Int
deriving Repr, Inhabited, DecidableEq
namespace Box
def point (x : Int) : Box := ⟨x,x⟩
def literal (n : Int) (d : Nat) : Box := ⟨(n*U)/(d:Int),-((-n*U)/(d:Int))⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box :=
  let p:=a.lo*b.lo; let q:=a.lo*b.hi; let r:=a.hi*b.lo; let s:=a.hi*b.hi
  let l:=min (min p q) (min r s); let h:=max (max p q) (max r s)
  ⟨l/U,-((-h)/U)⟩
def floorDiv (n d : Int) : Int := if d < 0 then (-n)/(-d) else n/d
def inv? (a : Box) : Option Box :=
  if a.hi < 0 || a.lo > 0 then some ⟨floorDiv (U*U) a.hi, -(floorDiv (-(U*U)) a.lo)⟩ else none
def mag (a : Box) : Nat := max a.lo.natAbs a.hi.natAbs
end Box

structure Jet where
  x : Box
  d : Array Box
deriving Inhabited, Repr, DecidableEq
def indices := Array.range 8
def zeroB : Box := Box.point 0
def oneB : Box := Box.point U
def undiff (b : Box) : Jet := ⟨b,Array.replicate 8 zeroB⟩
def variableJ (i : Nat) (atBox : Bool) : Jet :=
  let x:=shortCenter[i]!; let r:=if atBox then rad else 0
  ⟨⟨x-r,x+r⟩,indices.map fun j => if i=j then oneB else zeroB⟩
namespace Jet
def add (a b : Jet) : Jet := ⟨a.x.add b.x,indices.map fun i => a.d[i]!.add b.d[i]!⟩
def neg (a : Jet) : Jet := ⟨a.x.neg,a.d.map Box.neg⟩
def mul (a b : Jet) : Jet :=
  ⟨a.x.mul b.x,indices.map fun i => ((a.d[i]!).mul b.x).add (a.x.mul (b.d[i]!))⟩
def inv? (a : Jet) : Option Jet := do
  let v ← a.x.inv?
  return ⟨v,a.d.map fun da => ((da.neg.mul v).mul v)⟩
end Jet

structure Item where
  pt : Box
  jb : Jet
deriving Inhabited,DecidableEq
def logged (i : Nat) : Item :=
  let a:=lookup i
  let get (j : Nat) : Box := ⟨a[2*j]!,a[2*j+1]!⟩
  ⟨get 0,⟨get 1,indices.map fun j => get (j+2)⟩⟩
def line (i : Nat) : Option Item := do
  let cmd:=opcode i
  let f:=cmd/(16384*16384); let l:=cmd/16384%16384; let r:=cmd%16384
  match f with
  | 0 => do
    guard (l<shortQ.size)
    let (n,d):=shortQ[l]!
    guard (0<d)
    let x:=Box.literal n d
    pure ⟨x,undiff x⟩
  | 1 => do
    guard (l<8); pure ⟨Box.point shortCenter[l]!,variableJ l true⟩
  | 2 => do
    guard (l<i && r<i)
    let a:=logged l;let b:=logged r
    pure ⟨a.pt.add b.pt,a.jb.add b.jb⟩
  | 3 => do
    guard (l<i)
    let a:=logged l;pure ⟨a.pt.neg,a.jb.neg⟩
  | 4 => do
    guard (l<i && r<i)
    let a:=logged l;let b:=logged r
    pure ⟨a.pt.mul b.pt,a.jb.mul b.jb⟩
  | 5 => do
    guard (l<i)
    let a:=logged l;let v←a.pt.inv?;let w←a.jb.inv?;pure ⟨v,w⟩
  | _ => none
def lineOK (i : Nat) := decide (line i = some (logged i))
def pageOK (a n : Nat) := (List.range n).all (fun j => lineOK (a+j))
def dot8 (f : Nat → Box) : Box := indices.foldl (fun acc j => acc.add (f j)) zeroB
def off (i : Nat) := (dot8 (fun j => (Box.point shortM[i]![j]!).mul (logged shortOut[j]!).pt)).mag
def entry (i j : Nat) :=
  let q:=dot8 (fun h => (Box.point shortM[i]![h]!).mul ((logged shortOut[h]!).jb.d[j]!))
  ((if i=j then oneB else zeroB).sub q).mag
def lip (i : Nat) := (List.range 8).foldl (fun a j => a+entry i j) 0
end ERKShort
