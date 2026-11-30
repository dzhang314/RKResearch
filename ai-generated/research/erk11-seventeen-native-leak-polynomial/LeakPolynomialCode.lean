module

public import SquarePolynomialCode
public import ClockMeshCode

@[expose] public section

namespace ERKPhysical.Leak
open Cards ClockMesh FinalQuadratic
set_option maxRecDepth 170000
set_option maxHeartbeats 0

def P5const : List (Int×Nat) := [(0,1),(1,42),(-1,3),(4,3),(-2,1),(1,1),(0,1)]
def P6const : List (Int×Nat) := [(0,1),(-1,132),(5,33),(-10,11),(25,11),(-5,2),(1,1)]

def coeffs {R : Type} (a : Arithmetic R) (c : List (Int×Nat)) : List R :=
  c.map fun (p,q)=>a.lit p q

def mix {R : Type} (a : Arithmetic R) (u : R) : List R :=
  let p:=coeffs a P5const
  let q:=coeffs a P6const
  let pU:=ev a u p
  let qU:=ev a u q
  List.zipWith (fun x y=>subR a (a.mul qU x) (a.mul pU y)) p q

/-- The head of the partial quotient is retained alongside its full
increasing-coefficient sequence so synthetic Horner division only needs
the three arithmetic operations that are already checked on addresses. -/
def synthetic {R : Type} (o : Arithmetic R) (u : R) :
    List R→R×List R
  | []=>(o.lit 0 1,[])
  | c::cs=>
    let p:=synthetic o u cs
    let h:=o.add c (o.mul u p.1)
    (h,h::p.2)

def Gcode {R : Type} (o : Arithmetic R) (u s : R) : List R :=
  (synthetic o u (mix o u).tail).2.map (fun a=>o.mul a s)

/-- Scale address 105 belongs to the real construction prefix. This is not
the independently named signed split amplitude at address 6. -/
def leakScale : Nat := 105

theorem exactGRegisterList : Gcode arRef (some 3) (some leakScale)=gIds.map some := by decide +kernel

#print axioms exactGRegisterList
end ERKPhysical.Leak
