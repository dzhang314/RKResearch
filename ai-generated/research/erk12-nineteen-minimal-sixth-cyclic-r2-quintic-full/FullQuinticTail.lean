module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FullQuintic

abbrev Poly := List Int

def add : Poly → Poly → Poly
  | [], g => g
  | f, [] => f
  | x :: f, y :: g => (x+y) :: add f g

def scale (k : Int) (f : Poly) : Poly := f.map (k*·)

def sub (f g : Poly) : Poly := add f (scale (-1) g)

def mul : Poly → Poly → Poly
  | [], _ => []
  | x :: f, g => add (scale x g) (0 :: mul f g)

def norm (f : Poly) : Poly := (f.reverse.dropWhile (· == 0)).reverse

def det3 (f g h : Poly × Poly × Poly) : Poly :=
  let (a,b,c) := f
  let (d,e,r) := g
  let (k,l,m) := h
  norm (add (sub (mul a (sub (mul e m) (mul r l)))
                 (mul b (sub (mul d m) (mul r k))))
            (mul c (sub (mul d l) (mul e k))))

def delta : Poly := [1,-8,10]

-- First two genuine primitive rows are cleared by 12 and 120.
def leadDet : Poly :=
  det3 ([-6],[-2],[-1]) ([-20],[-10],[-6]) ([1],[0,1],[0,0,1])

def replacementDet : Poly :=
  det3 ([-6],[-2],[-2]) ([-20],[-10],[-5]) ([1],[0,1],[])

theorem leadDetExact : leadDet = scale 2 delta := by decide
theorem replacementExact : replacementDet = [-10,10] := by decide

-- Coefficients in s of (120 Delta) times the third (cost three) row.
def residueConstant : Poly :=
  norm (add (add (scale (-5) [0,-7,10]) (scale (-3) [7,0,-10])) (scale 2 delta))

def residueLinear : Poly := norm (scale 60 [-10,10])

theorem thirdEquation : residueConstant = [-19,19] ∧ residueLinear = [-600,600] := by decide

-- Augmented determinant on the next actual primitive: rows cleared by
-- 12, 120 and 1800 respectively. Thus the determinant is 4 Delta.
def nextDet : Poly :=
  det3 ([-1,2],[2,-6],[-1,2])
       ([-6,10],[10,-20],[-3,5])
       ([-57,90],[90,-150],[-19,30])

theorem nextDetExact : nextDet = scale 4 delta := by decide

-- In the active singular lambda=2 gate, after scaling a to one, the
-- constant and linear-in-U2 coefficients of the marked sum are 1 and 0.
def derivativeSequenceCheck : Bool :=
  (List.range 4).all fun n =>
    let z := Int.ofNat n
    ((-z)+(z+1) == 1) && (z-2*(z+1)+(z+2) == 0)

theorem derivativeRows : derivativeSequenceCheck = true := by decide

theorem budgets :
    6+5=11 ∧ 7+4=11 ∧ 8+3=11 ∧ 9+3=12 ∧
    4+1=5 ∧ 12-3-1=6+2 := by decide

end RKCert.Research.ERK12.FullQuintic
