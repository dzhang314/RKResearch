module

public import Init

/-! Core-only receipts for the two allowed eleven-site residue shapes.
The separate census derives why these are the only shapes at 13. -/

@[expose] public section

namespace RKResearch.Certified.DIRK12TwoCopyHeadGates13

def poly (C : List Nat) : List Nat :=
  C.foldl (fun f c => List.zipWith (fun a b => (a + (13-c)*b)%13)
                              (0 :: f) (f ++ [0])) [1]

def scalar (f : List Nat) (k : Nat) : Nat :=
  (f.zipIdx.foldl (fun n (a,i) => (n + a * (((i+k+1)%13)^11%13))%13) 0)

def y (j : Nat) : List Nat := poly (List.replicate j 1)

def payer (f : List Nat) (k j : Nat) : Nat :=
  ((y j).zipIdx.foldl (fun n (u,i) => (n + u * scalar f (i+k)) % 13) 0)

def M (C : List Nat) (j : Nat) : Nat :=
  if j % 2 = 0 then payer (poly C) 1 j else (13 - payer (poly C) 1 j) % 13

def cut (C : List Nat) (a b : Nat) : Nat :=
  let f := poly (C.filter (fun c => c != a && c != b))
  let ν₀ := payer f 1 3
  let ν₁ := payer f 2 3
  let ν₂ := payer f 3 3
  (ν₀*ν₂ + 13*13 - ν₁*ν₁)%13

def allCuts (C : List Nat) : List Nat :=
  C.flatMap fun a => (C.filter (fun b => a < b)).map (cut C a)

def first : List Nat := [3,4,5,7,9,12]
def second : List Nat := [3,5,7,8,10,11]

theorem literal_moments₁ : [M first 0,M first 1,M first 2] = [3,12,5] := by decide
theorem literal_moments₂ : [M second 0,M second 1,M second 2] = [11,11,6] := by decide
theorem literal_cuts₁ : allCuts first = [2,1,4,1,10,8,6,8,2,3,4,1,3,4,1] := by decide
theorem literal_cuts₂ : allCuts second = [6,7,8,11,2,12,10,4,9,3,9,4,1,12,10] := by decide

end RKResearch.Certified.DIRK12TwoCopyHeadGates13
