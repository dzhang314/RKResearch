module

public import Init

/-! Finite arithmetic in the fourth fixed ERK10 witness's coverage certificate.
The link with coefficient fields and Chebotarev is a separate mathematical proof. -/

@[expose] public section
namespace RKCert.ERK10FourthWitnessDensity

def rows : List Nat :=
  [0b01101011, 0b01101001, 0b10101011, 0b11111111,
   0b01001110, 0b00110000, 0b10101000, 0b01100011]

def combine (mask : Nat) : Nat :=
  rows.zipIdx.foldl (fun n (r,k) => if mask.testBit k then n ^^^ r else n) 0

theorem quadraticCharactersIndependent :
    (List.range 255).all (fun k => combine (k+1) != 0) = true := by decide +kernel

abbrev State := Nat × Nat × Bool

def points : List State :=
  (List.range 3).flatMap fun i => (List.range 3).flatMap fun j =>
    if i == j then [] else [(i,j,false),(i,j,true)]

def perms : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def action (permutation : List Nat) (signs : Nat) (X : State) : State :=
  let (i,j,b) := X
  (permutation[i]!, permutation[j]!, xor b (signs.testBit i))

def iterate (k : Nat) (f : State → State) (X : State) : State :=
  match k with
  | 0 => X
  | k+1 => f (iterate k f X)

def fixedCount (k : Nat) : Nat :=
  (perms.flatMap (fun p => (List.range 8).map fun s => (p,s))).countP fun (p,s) =>
    points.any (fun X => iterate k (action p s) X == X)

theorem fixedEmbeddingCounts :
    [1,2,3,4,5,6].map fixedCount = [7,32,15,32,7,48] := by decide +kernel

end RKCert.ERK10FourthWitnessDensity

#print axioms RKCert.ERK10FourthWitnessDensity.quadraticCharactersIndependent
#print axioms RKCert.ERK10FourthWitnessDensity.fixedEmbeddingCounts
