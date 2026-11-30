module

public import Init

@[expose] public section
namespace RKCert.ReviewedNative.ERK10HalfTwoFibreScalars

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private abbrev PP := Nat × Nat
private abbrev Cell := PP × PP

private def cPoly : List (List Nat) :=
  [[709, 17, 137, 385],
   [618, 545, 365, 570],
   [269, 699, 531, 174],
   [17, 354, 33, 414],
   [528, 39, 516, 69]]

private def dHead : List (List Nat) :=
  [[0, 674, 42, 234, 549],
   [0, 437, 171, 675, 444],
   [196, 66, 549, 48, 312],
   [105, 246, 639, 696, 153],
   [333, 657, 441, 270, 234]]

private def dTail : List (List Nat) :=
  [[16],
   [691],
   [141],
   [399],
   [225]]

private def dInner : List (List Nat) :=
  [[4, 693, 49]]

private def hom1 (u : PP) (m : Nat) (p : List Nat) : Nat :=
  match p.reverse with
  | [] => 0
  | a :: rest =>
    (rest.foldl (fun (acc, wt) q =>
         let newWt := (wt * u.2) % m
         ((acc * u.1 + q * newWt) % m, newWt)) (a % m, 1)).1

private def homEval (p : List (List Nat)) (u v : PP) (m : Nat) : Nat :=
  hom1 u m (p.map (hom1 v m))

private def isSquare3 (z : Nat) : Nat → Bool
  | 0 => true
  | 1 => z % 3 != 2
  | k + 2 => z % 3 == 1 || (z % 9 == 0 && isSquare3 (z / 9) k)

private def good (k : Nat) (z : Cell) : Bool :=
    let m := 3^k
    homEval cPoly z.1 z.2 m == 0 &&
      isSquare3 (homEval dHead z.1 z.2 m) k &&
      isSquare3 (homEval dTail z.1 z.2 m) k &&
      isSquare3 (homEval dInner z.1 z.2 m) k

private def prof (xs ys : List PP) : List Cell :=
  xs.flatMap fun x => ys.map fun y => (x,y)

private def liftPoint (m : Nat) (z : PP) : List PP :=
  (List.range 3).map fun d =>
     if z.2 = 1 then (z.1+d*m,1) else (1,z.2+d*m)

private def step (k : Nat) (previous : List Cell) : List Cell :=
  let m := 3^(k-1)
  (previous.flatMap fun (u,v) =>
      prof (liftPoint m u) (liftPoint m v)).filter (good k)

private def base : List PP := [(0,1),(1,1),(2,1),(1,0)]
private def L1 : List Cell := [((1,0),(0,1)),((1,0),(1,0))]
private def L2 : List Cell := [((1,6),(0,1)),((1,6),(3,1)),((1,6),(6,1))]
theorem levelOne : (prof base base).filter (good 1) = L1 := by decide +kernel
theorem levelTwo : step 2 L1 = L2 := by decide +kernel

private def U : List Nat := [195,306,270,162]
private def convolution (A B : List Nat) : List Nat :=
  (List.range (A.length + B.length - 1)).map fun k =>
    ((List.range (k+1)).foldl (fun n i =>
      n + (A[i]?.getD 0) * (B[k-i]?.getD 0)) 0) % 729
private def u2 : List Nat := [117, 513, 648, 243, 0, 0, 0]
private def u3 : List Nat := [216, 243, 0, 0, 0, 0, 0, 0, 0, 0]
private def u4 : List Nat := [567, 486, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem powerTwo : convolution U U = u2 := by decide +kernel
theorem powerThree : convolution u2 U = u3 := by decide +kernel
theorem powerFour : convolution u3 U = u4 := by decide +kernel

private def powers : List (List Nat) := [[1],U,u2,u3,u4]

private def substituted (pol : List (List Nat)) (k m : Nat) : Nat :=
  (pol.zipIdx.foldl (fun acc (row,i) =>
    let power := (powers[pol.length - 1 - i]?).getD []
    row.zipIdx.foldl (fun a (c,j) =>
      if j ≤ k then a + c * 3^j * power[k-j]?.getD 0 else a) acc) 0) % m

theorem cCoefficients :
    (List.range 17).map (fun k => substituted cPoly k 729) =
    List.replicate 17 0 := by decide +kernel

theorem headCoefficients :
    (List.range 17).map (fun k => substituted dHead k 729) =
    [0,0,0,486,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

theorem tailCoefficients :
    (List.range 17).map (fun k => substituted dTail k 81) =
    [54,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by decide +kernel

theorem derivativeAtResidue :
    (cPoly[3]?.getD [])[0]?.getD 0 % 3 = 2 := by decide +kernel

theorem tailSquareNeedsOne : ∀ t : Fin 3, t.val ≠ 1 →
    isSquare3 ((27 * (t.val + 2)) % 81) 4 = false := by decide +kernel

theorem headObstruction : isSquare3 486 6 = false := by decide +kernel

#print axioms levelOne
#print axioms levelTwo
#print axioms powerTwo
#print axioms powerThree
#print axioms powerFour
#print axioms cCoefficients
#print axioms headCoefficients
#print axioms tailCoefficients
#print axioms derivativeAtResidue
#print axioms tailSquareNeedsOne
#print axioms headObstruction

end RKCert.ReviewedNative.ERK10HalfTwoFibreScalars
