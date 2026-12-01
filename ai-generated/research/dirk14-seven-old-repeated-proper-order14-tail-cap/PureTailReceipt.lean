module

public import Init

public section

namespace PureTailReceipt

def coeff (p : List Rat) (i : Nat) : Rat := p[i]?.getD 0

def nRat (n : Nat) : Rat := Rat.ofInt (Int.ofNat n)

def mul (p q : List Rat) : List Rat :=
  (List.range (p.length + q.length - 1)).map fun i =>
    ((List.range (i+1)).map fun j => coeff p j * coeff q (i-j)).foldl (· + ·) 0

def add (p q : List Rat) : List Rat :=
  (List.range (max p.length q.length)).map fun i => coeff p i + coeff q i

def intTo (p : List Rat) (x : Rat) : Rat :=
  ((List.range p.length).map fun j => coeff p j * x^(j+1) / nRat (j+1)).foldl (· + ·) 0

-- For the two antepenultimate primitives, put the last clock y=1 and
-- substitute T=a*x. These are the three mixed unit moments of x-1.
def moment (i : Nat) : Rat := 1/nRat (i+2) - 1/nRat (i+1)

theorem exactAntepenultimateIntegrals :
    ([-3 * moment 0, moment 1] : List Rat) = [9/6,-1/6] ∧
    ([-3 * moment 0,4 * moment 1,-moment 2] : List Rat) = [18/12,-8/12,1/12] := by
  decide +kernel

theorem exactPenultimateIntegrals :
    intTo [3,-4,1] 3 = 0 ∧
    intTo [-3,1] 3 / (-2) = 9/4 ∧
    -intTo [0,3,-4,1] 3 = 9/4 := by
  decide +kernel

/-- The entire normalized cross difference, not samples of it. -/
theorem exactRankFactor :
    add (mul [1,-1] [18,-8,1]) [9,-1] =
      mul (mul [3,-1] [3,-1]) [3,-1] := by
  decide +kernel

#print axioms exactAntepenultimateIntegrals
#print axioms exactPenultimateIntegrals
#print axioms exactRankFactor

end PureTailReceipt
