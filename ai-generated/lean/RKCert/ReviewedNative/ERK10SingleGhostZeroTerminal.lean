module

public import Init

@[expose] public section

namespace RKResearch.ERK10SingleGhostZeroTerminal
set_option maxRecDepth 20000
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
private def detOK (p w d e : Nat) (repeatP : Bool) : Bool := Id.run do
  let t := red (126*p)
  let k := red ((neg (w*w))*(w+neg p)*inv (red (t^3)))
  let j := prim (hull [0,t,p,w])
  let f := hull [if repeatP then p else w,e,1]
  let g := 0::f
  let ell := fun v => red ((p+neg w)*atP v t+(w+neg t)*atP v p*inv 247
                         +(t+neg p)*atP v w*inv k)
  let area := fun v => atP (prim (mul v j)) 1
  return t != 0 && t != 1 && t != p && t != w && t != d && t != e &&
    k != 0 && red (ell f * area g) != red (ell g * area f)

private def full (repeatP : Bool) : Bool :=
  roots.all (fun p => roots.all (fun w => roots.all (fun d => roots.all (fun e =>
    p==w || p==d || p==e || w==d || w==e || d==e || detOK p w d e repeatP))))

theorem repeatedW : full false = true := by rfl
theorem repeatedP : full true = true := by rfl


private def mark (p q : Nat) : Nat := Id.run do
  let t := red (126*p)
  return if p==q then 1 else
    red (t^3*(t+neg p)*(t+neg q)+(1+neg p)^2*(1+neg q)*t*lob t)
private def moment := roots.foldl (fun n p =>
  (0::roots).foldl (fun j q => red (j * mark p q)) n) 1

theorem allSixteen : moment = 246 := by rfl

end RKResearch.ERK10SingleGhostZeroTerminal
#print axioms RKResearch.ERK10SingleGhostZeroTerminal.repeatedW
#print axioms RKResearch.ERK10SingleGhostZeroTerminal.repeatedP
#print axioms RKResearch.ERK10SingleGhostZeroTerminal.allSixteen
