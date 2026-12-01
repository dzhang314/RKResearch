module
public import Init

@[expose] public section

namespace ERK12.FiveHeadProperZeroCalibration

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum+a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb i : Nat) : Nat :=
  if i < lb then dot 0 a (bRev.drop (lb-1-i))
  else dot 0 a (List.replicate (i+1-lb) 0 ++ bRev)

def leading (f g : List Nat) (n m a b : Nat) : Bool :=
  f.length == n+1 && g.length == m+1 &&
    ((f.getLast?.getD 0)*a)%59 == 1 && ((g.getLast?.getD 0)*b)%59 == 1

def block (f g uRev vRev : List Nat) (n m start len : Nat) : Bool :=
  uRev.length == m && vRev.length == n &&
    (List.range len).all (fun i =>
      let j := start+i
      (coeff f uRev m j + coeff g vRev n j)%59 == if j == 0 then 1 else 0)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 6).all (fun n => 43%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    (2*30-1 : Nat)%59 = 0 ∧
    (66*29^4 + 84*29^2 + 1 : Nat)%59 = (132*29^3+18*29 : Nat)%59 :=
  by decide

def r30GateF : List Nat := [
  10, 6, 21, 16, 15, 11, 7, 24, 35, 28, 29, 52, 8, 18, 55, 16, 48, 19, 7, 1,
  52]

def r30GateG : List Nat := [
  25, 44, 17, 26, 37, 29, 41, 37, 51, 18, 50, 32, 24, 33, 10, 36, 36, 56, 15, 30,
  19, 50, 0, 9, 0, 49, 13, 39, 25]

def r30GateURev : List Nat := [
  11, 27, 51, 1, 39, 49, 32, 12, 1, 5, 33, 42, 11, 43, 42, 13, 35, 20, 35, 32,
  9, 39, 43, 52, 22, 13, 44, 11]

def r30GateVRev : List Nat := [
  55, 11, 21, 39, 41, 31, 15, 56, 26, 26, 17, 12, 50, 41, 39, 1, 17, 14, 47, 57]

theorem r30GateLeading : leading r30GateF r30GateG 20 28 42 26 = true := by decide
theorem r30GateBlock0 : block r30GateF r30GateG r30GateURev r30GateVRev 20 28 0 26 = true := by decide
theorem r30GateBlock1 : block r30GateF r30GateG r30GateURev r30GateVRev 20 28 26 22 = true := by decide

def r29GateF : List Nat := [
  49, 32, 12, 1, 49, 46, 56, 49, 44, 3, 29, 45, 30, 18, 19, 52, 29, 55, 27, 31,
  52]

def r29GateG : List Nat := [
  34, 38, 12, 44, 41, 29, 54, 44, 15, 46, 29, 23, 55, 35, 53, 21, 21, 50, 26, 19,
  2, 24, 39, 20, 24, 38, 39, 29, 25]

def r29GateURev : List Nat := [
  22, 11, 25, 0, 23, 58, 17, 16, 30, 12, 14, 4, 21, 30, 3, 12, 8, 30, 50, 34,
  38, 52, 29, 35, 42, 29, 44, 2]

def r29GateVRev : List Nat := [
  51, 37, 43, 54, 37, 16, 38, 28, 11, 34, 23, 32, 55, 44, 20, 41, 18, 9, 7, 44]

theorem r29GateLeading : leading r29GateF r29GateG 20 28 42 26 = true := by decide
theorem r29GateBlock0 : block r29GateF r29GateG r29GateURev r29GateVRev 20 28 0 26 = true := by decide
theorem r29GateBlock1 : block r29GateF r29GateG r29GateURev r29GateVRev 20 28 26 22 = true := by decide

-- Each product has degree below the sum of the two checked degrees.
end ERK12.FiveHeadProperZeroCalibration
