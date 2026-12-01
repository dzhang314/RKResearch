module

public import Init

public section

namespace LobattoSupportReceipt

def nRat (x : Nat) : Rat := Rat.ofInt (Int.ofNat x)
def lowerNumerators : List Nat :=
  [64129925745,204149909283,395350391048,604649608951,795850090716,935870074254]

structure Interval where
  lo : Rat
  hi : Rat

def Z : Interval := ⟨0,0⟩
def O : Interval := ⟨1,1⟩
def rootBox (i : Nat) : Interval :=
  let n := lowerNumerators[i]?.getD 0
  ⟨nRat n / 10^12,nRat (n+1) / 10^12⟩

def add (x y : Interval) : Interval := ⟨x.lo+y.lo,x.hi+y.hi⟩
def neg (x : Interval) : Interval := ⟨-x.hi,-x.lo⟩
def mul (x y : Interval) : Interval :=
  let (a,b,c,d) := (x.lo*y.lo,x.lo*y.hi,x.hi*y.lo,x.hi*y.hi)
  ⟨min (min a b) (min c d), max (max a b) (max c d)⟩

def moment (j : Nat) : Rat := if j % 2 == 0 then 1/nRat (j+1) else 0

def orth (j : Nat) : Rat :=
  -5*moment j + 140*moment (j+2) - 630*moment (j+4) +
  924*moment (j+6) - 429*moment (j+8)

theorem allSixMoments :
    (List.range 6).all (fun j => orth j == 0) = true := by
  decide +kernel

def hfun (X : Rat) : Rat :=
  let U := 2*X-1
  429*U^6-495*U^4+135*U^2-5

def isolate (i : Nat) : Bool :=
  let x := rootBox i
  decide (0 < x.lo ∧ x.lo < x.hi ∧ x.hi < 1 ∧ hfun x.lo * hfun x.hi < 0)

theorem allSixIsolated : (List.range 6).all isolate = true := by
  decide +kernel

theorem isolateDisjoint :
    (List.range 5).all (fun i => decide ((rootBox i).hi < (rootBox (i+1)).lo)) = true := by
  decide +kernel

def coeff (p : List Interval) (i : Nat) : Interval := p[i]?.getD Z

def mulRoot (p : List Interval) (x : Interval) : List Interval :=
  (List.range (p.length+1)).map fun j =>
    add (if j == 0 then Z else coeff p (j-1)) (neg (mul x (coeff p j)))

def prim (p : List Interval) : List Interval :=
  Z :: (List.range p.length).map fun j =>
    let x := coeff p j
    ⟨x.lo / nRat (j+1),x.hi / nRat (j+1)⟩

def ev (x : Interval) (p : List Interval) : Interval :=
  p.foldr (fun t a => add t (mul x a)) Z

def supportOf (m : Nat) : List Nat := (List.range 6).filter (Nat.testBit m)
def legal (i m : Nat) : Bool :=
  !(Nat.testBit m i) && decide ((supportOf m).length ≤ 3)

def checked (i m : Nat) : Bool :=
  if legal i m then
    let p := (i :: supportOf m).foldl (fun p j => mulRoot p (rootBox j)) [O]
    let v := ev (rootBox i) (prim p)
    decide (v.hi < -(4 : Rat)/10^6 ∨ (4 : Rat)/10^6 < v.lo)
  else true

def completeAt (i : Nat) : Bool := (List.range 64).all (checked i)

theorem exactly26SupportsPerEndpoint :
    (List.range 6).map (fun i => ((List.range 64).filter (legal i)).length) =
      [26,26,26,26,26,26] := by
  decide +kernel

theorem endpoint0 : completeAt 0 = true := by decide +kernel
theorem endpoint1 : completeAt 1 = true := by decide +kernel
theorem endpoint2 : completeAt 2 = true := by decide +kernel
theorem endpoint3 : completeAt 3 = true := by decide +kernel
theorem endpoint4 : completeAt 4 = true := by decide +kernel
theorem endpoint5 : completeAt 5 = true := by decide +kernel

#print axioms allSixMoments
#print axioms allSixIsolated
#print axioms isolateDisjoint
#print axioms exactly26SupportsPerEndpoint
#print axioms endpoint0
#print axioms endpoint1
#print axioms endpoint2
#print axioms endpoint3
#print axioms endpoint4
#print axioms endpoint5

end LobattoSupportReceipt
