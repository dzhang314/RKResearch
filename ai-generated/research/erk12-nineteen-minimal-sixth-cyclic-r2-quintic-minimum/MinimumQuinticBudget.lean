module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.MinimumQuintic

-- The first of seven chosen active rows may have a gap behind it; j≥2
-- sees only the contiguous last six actual physical positions.
def newtonIndices : List Nat := [2,3,4,5]

def gradeExtension : Bool :=
  newtonIndices.all (fun j =>
    (List.range (7-j)).all (fun k => k == 0 || (k+j-1 <= 5 && k <= 4)))

def annihilatorBudget : Bool :=
  newtonIndices.all (fun j =>
    (List.range (5-j)).all (fun m => m+2 <= 4 && m+1+j <= 5))

def commutatorBudget : Bool :=
  ([(0,0), (1,0), (2,0), (0,1), (1,1), (0,2)] : List (Nat × Nat)).all
    (fun (a,m) => a+2+m <= 4)

theorem paidRoom :
    gradeExtension = true ∧ annihilatorBudget = true ∧
    commutatorBudget = true := by decide

theorem actualPositions : (newtonIndices.map fun j => 7-j) = [5,4,3,2] := by decide

theorem wordDifference (u v w s : Int) :
    (u * v - s * w) - ((u - 1) * v - s * w) = v := by
  rw [Int.sub_mul, Int.one_mul]
  omega

end RKCert.Research.ERK12.MinimumQuintic
