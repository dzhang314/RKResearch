module

public import Init

/-! Small exact F13 scalar gates for a true high-zero row (or several)
with at most seven distinct nonzero high clocks. -/

@[expose] public section
namespace RKCert.ERK10MixedZeroLowVisible

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def inv (x : Int) : Int :=
  (#[0,1,7,9,10,8,11,2,5,3,4,6,12] : Array Int).getD ((x % 13).toNat) 0

def markSquare (rows : List (Int × Int × Int)) : Int :=
  (rows.foldl (fun a (x,w,l) => a+w*l*l*inv x) 0) % 13

def six : List (Int × Int × Int) :=
  [(1,3,10),(3,7,9),(4,8,8),(7,4,6),(10,8,7),(11,7,7)]

def seven : List (List (Int × Int × Int)) := [
 [(1,3,7),(2,0,1),(3,7,5),(4,8,3),(7,4,12),(10,8,1),(11,7,1)],
 [(1,9,8),(2,8,11),(3,6,3),(6,10,10),(8,10,9),(11,6,11),(12,8,1)],
 [(1,8,4),(2,6,1),(5,3,2),(8,4,2),(9,11,1),(10,12,1),(11,3,1)],
 [(1,6,9),(3,3,3),(4,12,7),(5,11,9),(6,4,10),(9,3,11),(12,6,1)],
 [(1,3,7),(3,7,5),(4,8,3),(5,0,2),(7,4,12),(10,8,1),(11,7,1)],
 [(1,3,7),(3,7,5),(4,8,3),(6,0,8),(7,4,12),(10,8,1),(11,7,1)],
 [(1,3,7),(3,7,5),(4,8,3),(7,4,12),(8,0,2),(10,8,1),(11,7,1)],
 [(1,3,7),(3,7,5),(4,8,3),(7,4,12),(9,0,1),(10,8,1),(11,7,1)],
 [(1,3,12),(3,7,3),(4,8,7),(7,4,2),(10,8,11),(11,7,11),(12,0,1)]]

theorem six_marked_square_nonzero : markSquare six = 7 := by decide +kernel
theorem seven_marked_square_nonzero :
    seven.map markSquare = [2,1,3,6,2,2,2,2,8] := by decide +kernel

def choose (n : Nat) : List Int → List (List Int)
  | [] => if n == 0 then [[]] else []
  | a :: as =>
      if n == 0 then [[]] else
        (choose (n-1) as).map (fun xs => a :: xs) ++ choose n as

def mulLinear (a : List Int) (v : Int) : List Int :=
  (List.range (a.length+1)).map (fun i =>
      ((if i == 0 then 0 else a.getD (i-1) 0) - v*a.getD i 0)%13)

def hull (mesh : List Int) : List Int := mesh.foldl mulLinear [1]

def moment (a : List Int) (k : Nat) : Int :=
  ((List.range a.length).foldl (fun u j => u+a.getD j 0 * inv (Int.ofNat (k+j+1))) 0)%13

def admissibleWithFirst (x : Int) : List (List Int) :=
  (choose 3 ([2,3,4,5,6,7,8,9,10,11,12].filter (x < ·))).filter fun tail =>
    (List.range 4).all (fun k => moment (hull (0::1::x::tail)) k == 0)

-- A precision-nine rule on at most six scalar sites, with anchors 0 and 1,
-- would annihilate its monic hull and its first three marks.  A missing
-- site can be added with score zero. These eight head strata are exhaustive.
theorem no_anchored_first2 : admissibleWithFirst 2 = [] := by decide +kernel
theorem no_anchored_first3 : admissibleWithFirst 3 = [] := by decide +kernel
theorem no_anchored_first4 : admissibleWithFirst 4 = [] := by decide +kernel
theorem no_anchored_first5 : admissibleWithFirst 5 = [] := by decide +kernel
theorem no_anchored_first6 : admissibleWithFirst 6 = [] := by decide +kernel
theorem no_anchored_first7 : admissibleWithFirst 7 = [] := by decide +kernel
theorem no_anchored_first8 : admissibleWithFirst 8 = [] := by decide +kernel
theorem no_anchored_first9 : admissibleWithFirst 9 = [] := by decide +kernel

end RKCert.ERK10MixedZeroLowVisible

#print axioms RKCert.ERK10MixedZeroLowVisible.six_marked_square_nonzero
#print axioms RKCert.ERK10MixedZeroLowVisible.seven_marked_square_nonzero
#print axioms RKCert.ERK10MixedZeroLowVisible.no_anchored_first2
#print axioms RKCert.ERK10MixedZeroLowVisible.no_anchored_first3
#print axioms RKCert.ERK10MixedZeroLowVisible.no_anchored_first4
#print axioms RKCert.ERK10MixedZeroLowVisible.no_anchored_first5
#print axioms RKCert.ERK10MixedZeroLowVisible.no_anchored_first6
#print axioms RKCert.ERK10MixedZeroLowVisible.no_anchored_first7
#print axioms RKCert.ERK10MixedZeroLowVisible.no_anchored_first8
#print axioms RKCert.ERK10MixedZeroLowVisible.no_anchored_first9
