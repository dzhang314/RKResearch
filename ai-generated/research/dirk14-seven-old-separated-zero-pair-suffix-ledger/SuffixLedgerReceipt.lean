module

public import Init

public section

namespace SuffixLedgerReceipt

/-- Coefficients are listed in ascending degree; the receipt is finite
    arithmetic, not a formalization of the real tableau theorem. -/
def coeff (p : List Rat) (i : Nat) : Rat := p[i]?.getD 0

def nRat (n : Nat) : Rat := Rat.ofInt (Int.ofNat n)

def add (p q : List Rat) : List Rat :=
  (List.range (max p.length q.length)).map fun i => coeff p i + coeff q i

def neg (p : List Rat) : List Rat := p.map Neg.neg

def scale (a : Rat) (p : List Rat) : List Rat := p.map fun c => a * c

def mul (p q : List Rat) : List Rat :=
  (List.range (p.length + q.length - 1)).map fun i =>
    ((List.range (i + 1)).map fun j => coeff p j * coeff q (i-j)).foldl (· + ·) 0

def pow (p : List Rat) : Nat → List Rat
  | 0 => [1]
  | n + 1 => mul p (pow p n)

def intFromZero (p : List Rat) : List Rat :=
  0 :: (List.range p.length).map (fun j => coeff p j / nRat (j+1))

def int01 (p : List Rat) : Rat := (intFromZero p).foldl (· + ·) 0

def sigma (j : Nat) : List Rat :=
  mul [0,-1,1] (add (pow [0,1] j) [-6/(nRat (j+2) * nRat (j+3))])

def ibpCheck (j m : Nat) : Bool :=
  int01 (mul (pow [1,-1] m) (intFromZero (sigma j))) ==
    int01 (mul (pow [1,-1] (m+1)) (sigma j)) / nRat (m+1)

theorem exactRestoreMoments :
    ([1,2,3] : List Nat).all
      (fun j => ((int01 (sigma j)) == 0) &&
                 (List.range 7).all (fun m => ibpCheck j m)) = true := by
  decide +kernel

def monoObstruction (j : Nat) : List Rat :=
  add (mul (pow [0,1] j) [-1,3]) (neg (mul [0,0,1] [3,-1]))

theorem exactMonomialFactors :
    (List.range 4).map monoObstruction =
      [[-1,3,-3,1], [0,-1,0,1], [0,0,-4,4], [0,0,-3,0,3]] := by
  decide +kernel

#print axioms exactRestoreMoments
#print axioms exactMonomialFactors

end SuffixLedgerReceipt
