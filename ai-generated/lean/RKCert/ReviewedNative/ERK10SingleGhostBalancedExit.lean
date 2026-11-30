module

public import Init

/-! Small scalar part of the balanced sole-ghost exit. The chronology,
rooted masks and characteristic-zero lifting are proved in the companion note. -/

@[expose] public section
namespace RKResearch.ERK10SingleGhostBalancedExit
open Lean.Grind
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {K : Type} [CommRing K]

theorem primitiveFactor (x : K) :
    2*x^5-5*x^4-4*x^3+12*x^2 = x^2*(x-2)^2*(2*x+3) := by grind only

theorem contactFactor (x : K) :
    x*(x-2)*(5*x^2-6) - (x-2)*x^2*(x-2)
      = 2*(2*x+3)*x*(x-1)*(x-2) := by grind only

private def red (n : Nat) := n%251
private def neg (n : Nat) := 251 - n%251
private def lob (x : Nat) := red (42*x^4+167*x^3+56*x^2+237*x+1)
private def roots : List Nat := [15,94,158,237]

theorem split251 : (List.range 251).filter (fun x => lob x == 0) = roots := by decide

-- Low-to-high coefficient lists. All divisions below are by residues
-- checked nonzero or by the positive primitive denominators ≤ 10.
private def plus : List Nat → List Nat → List Nat
  | [], q => q
  | q, [] => q
  | a::p,b::q => red (a+b) :: plus p q
private def mul : List Nat → List Nat → List Nat
  | [],_ => []
  | a::p,q => plus (q.map (fun b => red (a*b))) (0 :: mul p q)
private def hull (xs : List Nat) := xs.foldl (fun q a => mul q [neg a,1]) [1]
private def atP (p : List Nat) (x : Nat) := p.foldr (fun a b => red (a+x*b)) 0
private def inv (x : Nat) := red (x^249)
private def prim (p : List Nat) :=
  0::(p.zipIdx.map (fun z => red (z.1 * inv (z.2+1))))
private def detOK (p w d e : Nat) (origin : Bool) : Bool := Id.run do
  let t := red (126*p)
  let k := red ((neg (w*w))*(w+neg p)*inv (red (t^3)))
  let j := prim (hull [0,t,p,w])
  let f := hull [if origin then 0 else d,e,1]
  let g := 0::f
  let ell := fun v => red ((p+neg w)*atP v t+(w+neg t)*atP v p*inv 247
                         +(t+neg p)*atP v w*inv k)
  let area := fun v => atP (prim (mul v j)) 1
  return t != 0 && t != 1 && t != p && t != w && t != d && t != e &&
    k != 0 && red (ell f * area g) != red (ell g * area f)

private def full (origin : Bool) : Bool :=
  roots.all (fun p => roots.all (fun w => roots.all (fun d => roots.all (fun e =>
    p==w || p==d || p==e || w==d || w==e || d==e || detOK p w d e origin))))

theorem interiorSeam251 : full false = true := by decide
theorem originSeam251 : full true = true := by decide

end RKResearch.ERK10SingleGhostBalancedExit
#print axioms RKResearch.ERK10SingleGhostBalancedExit.primitiveFactor
#print axioms RKResearch.ERK10SingleGhostBalancedExit.contactFactor
#print axioms RKResearch.ERK10SingleGhostBalancedExit.split251
#print axioms RKResearch.ERK10SingleGhostBalancedExit.interiorSeam251
#print axioms RKResearch.ERK10SingleGhostBalancedExit.originSeam251
