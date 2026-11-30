module

public import Init.Grind

@[expose] public section

namespace SDIRK7HiddenHead
open Lean.Grind

/-- The fraction-free fourth-row polynomial identity on the genuinely cubic-pure
third row. No equality between unreduced scalar profiles on higher flags is used. -/
theorem fourthPolynomialExact {K : Type} [CommRing K] (u a : K) :
    (1+4*u-2*u^2)*(2*a^3-(12+3*u)*a^2+(18+12*u)*a-6*(1+u))
      -2*u^2*(3*(2-u)*a^2+6*(u-1)*a-6*((u-1)+(2-u)*a))
      +2*(a-1-2*u)*((2*u^2-4*u-1)*a^2+(-12*u^2+21*u+6)*a+6*u^2-9*u-3)
    = a^2*(4*u^3-12*u^2+3*u+2) := by grind

/-- The born gap and reverse rank identities, retaining the nonzero guard
as an explicit factor rather than dividing in a ring. -/
theorem terminalGhostCubic {K : Type} [CommRing K] (v b k : K)
    (read : -4*v^2*b*k=(1+2*v-v^2)*b*(1-(1+2*v-v^2))*k) :
    (v*b*k)*(v^3-4*v^2-v+2)=0 := by grind

structure Receipt where
  a : List (List Nat)
  b : List (List Nat)
  u : List (List Nat)
  v : List (List Nat)

def qzero : List Nat := [0,0,0,0,0,0]
def qone : List Nat := [1,0,0,0,0,0]
def p : Nat := 101

def qadd (a b : List Nat) : List Nat :=
  List.zipWith (fun x y => (x+y)%p) a b

/-- Ordinary cubic product reduced by α³=12α²−12α−32.
The reversal constants are α⁴=132α²−176α−384. -/
def cubicMul (a b : List Nat) : List Nat :=
  let a0 := a[0]!
  let a1 := a[1]!
  let a2 := a[2]!
  let b0 := b[0]!
  let b1 := b[1]!
  let b2 := b[2]!
  let c0 := a0*b0
  let c1 := a0*b1+a1*b0
  let c2 := a0*b2+a1*b1+a2*b0
  let c3 := a1*b2+a2*b1
  let c4 := a2*b2
  [(c0+69*c3+20*c4)%p, (c1+89*c3+26*c4)%p, (c2+12*c3+31*c4)%p]

/-- Basis [1,α,α²,β,αβ,α²β]. Modulo 101, β² has the two
cubic coefficients (20,92,12) + β(53,59,6). -/
def qmul (a b : List Nat) : List Nat :=
  let a0 := a.take 3
  let a1 := a.drop 3
  let b0 := b.take 3
  let b1 := b.drop 3
  let h := cubicMul a1 b1
  qadd (cubicMul a0 b0) (cubicMul h [20,92,12]) ++
  qadd (qadd (cubicMul a0 b1) (cubicMul a1 b0)) (cubicMul h [53,59,6])

def qpow (f n : Nat) (a : List Nat) : List Nat :=
  match f with
  | 0 => qone
  | f+1 =>
    if n==0 then qone else
      let c := qpow f (n/2) (qmul a a)
      if n%2==0 then c else qmul c a

/-- Local finite extension rootlessness and nonsquare checks. -/
def fieldCheck : Bool :=
  (List.range p).all
    (fun x => decide ((x*x*x+(12*p*p-12*x*x)+12*x+32)%p ≠ 0)) &&
  (qpow 25 ((p*p*p-1)/2) [42, 72, 41, 0, 0, 0] == [100,0,0,0,0,0])

/-- Convolution deliberately recomputes from the coefficient tables. -/
def conv (a b : List (List Nat)) (k : Nat) : List Nat :=
  (List.range (min (k+1) a.length)).foldl (fun r i =>
    match b[k-i]? with
    | none => r
    | some t => qadd r (qmul a[i]! t)) qzero

def coeffOK (q : List Nat) : Bool :=
  (q.length==6) && q.all (fun x => decide (x<p))

def wellformed (d : Receipt) : Bool :=
  [d.a,d.b,d.u,d.v].all (fun xs => xs.all coeffOK) &&
  !(d.a.getLastD qzero == qzero) && !(d.b.getLastD qzero == qzero)

def checkRange (d : Receipt) (base count : Nat) : Bool :=
  (List.range count).all (fun j=>
    let k := base+j
    qadd (conv d.a d.u k) (conv d.b d.v k) == (if k==0 then qone else qzero))

theorem fieldCheck_true : fieldCheck = true := by decide +kernel
#print axioms fourthPolynomialExact
#print axioms terminalGhostCubic
#print axioms fieldCheck_true

end SDIRK7HiddenHead

