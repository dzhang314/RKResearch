module

public import Program

@[expose] public section
namespace ERKContraction

def U : Int := (2:Nat)^scaleBits
def rad : Int := (2:Nat)^(scaleBits-radBits)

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
deriving Inhabited, Repr
def indices := Array.range 8
def zeroB : Box := Box.point 0
def oneB : Box := Box.point U
def undiff (b : Box) : Jet := ⟨b,Array.replicate 8 zeroB⟩
def variableJ (i : Nat) (atBox : Bool) : Jet :=
  let x:=center[i]!; let r:=if atBox then rad else 0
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
def eval (atBox : Bool) : Option (Array Jet) := do
  let mut reg : Array Jet := #[]
  for cmd in program do
    let f:=cmd/(radix*radix); let l:=cmd/radix%radix; let r:=cmd%radix
    let y : Jet ← match f with
      | 0 => do guard (l<constants.size); let (n,d):=constants[l]!; guard (0<d); pure <| undiff (Box.literal n d)
      | 1 => do guard (l<8); pure <| variableJ l atBox
      | 2 => do guard (l<reg.size && r<reg.size); pure <| (reg[l]!).add reg[r]!
      | 3 => do guard (l<reg.size); pure <| (reg[l]!).neg
      | 4 => do guard (l<reg.size && r<reg.size); pure <| (reg[l]!).mul reg[r]!
      | 5 => do guard (l<reg.size); (reg[l]!).inv?
      | _ => none
    reg:=reg.push y
  guard (outputs.size=8 && outputs.all fun j => j<reg.size)
  return outputs.map fun j => reg[j]!

def dot8 (f : Nat → Box) : Box := indices.foldl (fun acc j => acc.add (f j)) zeroB
def stats : Option (Nat × Nat) := do
  guard (center.size=8 && preM.size=8 && preM.all fun rr => rr.size=8)
  let pt ← eval false; let dom ← eval true
  let off:=indices.foldl (fun a i => max a (dot8 (fun j =>
    (Box.point (preM[i]![j]!)).mul (pt[j]!).x)).mag) 0
  let lip:=indices.foldl (fun a i => max a (indices.foldl (fun acc j =>
    let dot:=dot8 (fun h => (Box.point (preM[i]![h]!)).mul ((dom[h]!).d[j]!))
    acc+((if i=j then oneB else zeroB).sub dot).mag) 0)) 0
  return (off,lip)
def check : Bool := match stats with
  | none => false
  | some (off,lip) => off*2^180 < rad.natAbs && lip*2^70 < U.natAbs
def summary := stats.map fun (off,lip) => (rad.natAbs.log2-off.log2,U.natAbs.log2-lip.log2)
#eval summary.map (·.1) |>.getD 0
#eval summary.map (·.2) |>.getD 0
#eval check
end ERKContraction
