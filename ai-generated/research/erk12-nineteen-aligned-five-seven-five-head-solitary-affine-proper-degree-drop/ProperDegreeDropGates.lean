module
public import Init

@[expose] public section

namespace ERK12.FiveHeadProperDegreeDrop

def dot (sum : Nat) : List Nat → List Nat → Nat
  | a :: as, b :: bs => dot (sum+a*b) as bs
  | _, _ => sum

def coeff (a bRev : List Nat) (lb i : Nat) : Nat :=
  if i < lb then dot 0 a (bRev.drop (lb-1-i))
  else dot 0 a (List.replicate (i+1-lb) 0 ++ bRev)

def leading (f g : List Nat) (n m a b : Nat) : Bool :=
  f.length == n+1 && g.length == m+1 &&
    ((f.getLast?.getD 0)*a)%43 == 1 && ((g.getLast?.getD 0)*b)%43 == 1

def block (f g uRev vRev : List Nat) (n m start len : Nat) : Bool :=
  uRev.length == m && vRev.length == n &&
    (List.range len).all (fun i =>
      let j := start+i
      (coeff f uRev m j + coeff g vRev n j)%43 == if j == 0 then 1 else 0)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem primeCheck : (List.range 5).all (fun n => 43%(n+2) != 0) = true :=
  by decide

theorem nodeCheck :
    (2*22-1 : Nat)%43 = 0 ∧
    (66*9^4 + 84*9^2 + 1 : Nat)%43 = (132*9^3+18*9 : Nat)%43 :=
  by decide

def r22HighF : List Nat := [
  7, 25, 17, 20, 1, 39, 30, 20, 22, 19, 25, 38, 18, 11, 1, 14, 1, 23, 24, 31,
  2, 35, 6, 28, 18, 21, 17, 27, 0, 34, 36, 24, 25, 16, 9, 40, 34, 0, 11, 39,
  5, 4, 14, 2, 36, 9, 16, 9]

def r22HighG : List Nat := [
  34, 12, 14, 36, 14, 7, 25, 12, 24, 23, 25, 24, 11, 18, 2, 26, 37, 27, 6, 2,
  39, 38, 10, 15, 1, 27, 35, 26, 20, 12, 3, 41, 31, 32, 22, 40, 20, 40, 17, 9,
  4, 2, 30, 6, 23, 9, 18, 21, 6, 26, 22, 12, 38, 32, 11, 5, 15, 19, 16, 38,
  12, 11, 21, 22, 11, 0, 6, 0, 10, 13, 5, 11, 20, 13, 36, 38, 33, 33, 14, 12,
  15, 7, 25, 39, 27, 26, 12, 33, 17, 29, 9, 41, 29, 24, 25, 23, 17, 14, 21, 24,
  8, 7, 19, 37, 38, 10, 0, 38, 33, 24, 11, 11, 22, 19, 0, 28, 4, 7, 35, 3,
  38, 22, 20]

def r22HighURev : List Nat := [
  1, 36, 22, 36, 7, 18, 5, 22, 36, 18, 27, 1, 12, 10, 7, 21, 3, 14, 7, 31,
  8, 12, 26, 41, 7, 7, 16, 27, 21, 1, 9, 0, 19, 38, 24, 31, 3, 24, 19, 23,
  4, 41, 13, 18, 30, 15, 42, 41, 41, 29, 11, 13, 4, 21, 24, 12, 39, 36, 31, 15,
  33, 31, 9, 35, 12, 21, 14, 18, 2, 3, 34, 12, 8, 21, 2, 4, 0, 36, 24, 32,
  3, 8, 8, 3, 21, 8, 21, 22, 9, 13, 6, 30, 10, 15, 31, 21, 23, 16, 8, 21,
  18, 29, 2, 1, 22, 4, 41, 21, 2, 39, 1, 8, 33, 4, 0, 20, 0, 18, 37, 21,
  35, 1]

def r22HighVRev : List Nat := [
  6, 28, 24, 1, 6, 35, 32, 10, 25, 31, 27, 23, 26, 19, 39, 1, 26, 2, 35, 36,
  12, 14, 40, 30, 5, 21, 14, 34, 31, 40, 38, 25, 38, 33, 12, 14, 1, 17, 3, 3,
  15, 14, 38, 40, 0, 7, 15]

theorem r22HighLeading : leading r22HighF r22HighG 47 122 24 28 = true := by decide
theorem r22HighBlock0 : block r22HighF r22HighG r22HighURev r22HighVRev 47 122 0 26 = true := by decide
theorem r22HighBlock1 : block r22HighF r22HighG r22HighURev r22HighVRev 47 122 26 26 = true := by decide
theorem r22HighBlock2 : block r22HighF r22HighG r22HighURev r22HighVRev 47 122 52 26 = true := by decide
theorem r22HighBlock3 : block r22HighF r22HighG r22HighURev r22HighVRev 47 122 78 26 = true := by decide
theorem r22HighBlock4 : block r22HighF r22HighG r22HighURev r22HighVRev 47 122 104 26 = true := by decide
theorem r22HighBlock5 : block r22HighF r22HighG r22HighURev r22HighVRev 47 122 130 26 = true := by decide
theorem r22HighBlock6 : block r22HighF r22HighG r22HighURev r22HighVRev 47 122 156 13 = true := by decide

def r22LowF : List Nat := [
  10, 27, 20, 40, 1, 23, 36, 26, 35]

def r22LowG : List Nat := [
  7, 5, 18, 6, 34, 37, 24, 6, 19, 42, 6, 9, 19, 34, 17, 36, 37, 26, 36, 9,
  25]

def r22LowURev : List Nat := [
  37, 38, 22, 8, 37, 12, 22, 31, 10, 9, 21, 22, 25, 28, 28, 22, 1, 32, 40, 23]

def r22LowVRev : List Nat := [
  17, 14, 12, 7, 41, 26, 3, 41]

theorem r22LowLeading : leading r22LowF r22LowG 8 20 16 31 = true := by decide
theorem r22LowBlock0 : block r22LowF r22LowG r22LowURev r22LowVRev 8 20 0 26 = true := by decide
theorem r22LowBlock1 : block r22LowF r22LowG r22LowURev r22LowVRev 8 20 26 2 = true := by decide

def r9HighF : List Nat := [
  2, 3, 7, 7, 15, 31, 0, 17, 20, 2, 34, 27, 28, 26, 14, 0, 28, 16, 7, 40,
  34, 9, 32, 12, 11, 36, 18, 17, 20, 42, 27, 3, 30, 41, 33, 41, 36, 17, 27, 35,
  34, 17, 16, 4, 26, 10, 34, 9]

def r9HighG : List Nat := [
  42, 16, 0, 29, 3, 8, 8, 14, 4, 30, 34, 15, 4, 20, 40, 41, 13, 32, 6, 41,
  23, 39, 5, 33, 8, 19, 13, 37, 37, 23, 29, 7, 26, 4, 32, 36, 2, 22, 40, 34,
  41, 15, 36, 1, 6, 35, 24, 14, 1, 38, 28, 12, 3, 31, 36, 12, 29, 9, 5, 25,
  32, 12, 30, 23, 23, 1, 31, 18, 24, 34, 2, 1, 31, 24, 10, 16, 40, 11, 13, 25,
  8, 14, 0, 8, 39, 18, 10, 18, 5, 19, 7, 29, 36, 41, 18, 28, 35, 26, 2, 32,
  22, 2, 10, 15, 13, 23, 11, 10, 24, 28, 30, 34, 15, 37, 22, 12, 12, 8, 31, 10,
  4, 19, 14]

def r9HighURev : List Nat := [
  26, 1, 26, 30, 24, 40, 20, 7, 8, 17, 30, 10, 11, 16, 15, 29, 16, 13, 1, 35,
  41, 37, 9, 3, 14, 38, 13, 16, 18, 4, 35, 8, 7, 11, 15, 19, 16, 40, 3, 14,
  4, 25, 11, 31, 10, 14, 18, 22, 22, 15, 21, 8, 17, 37, 32, 16, 12, 18, 21, 14,
  35, 6, 34, 5, 3, 1, 24, 28, 38, 1, 25, 3, 23, 37, 9, 26, 18, 6, 24, 2,
  15, 6, 20, 37, 30, 30, 29, 37, 17, 23, 36, 15, 14, 18, 41, 6, 15, 9, 37, 23,
  23, 6, 17, 25, 32, 40, 21, 6, 11, 41, 37, 2, 36, 22, 2, 19, 30, 40, 42, 19,
  5, 9]

def r9HighVRev : List Nat := [
  14, 37, 34, 23, 22, 25, 2, 40, 17, 23, 41, 34, 40, 27, 28, 18, 34, 37, 16, 13,
  38, 15, 13, 20, 18, 32, 27, 20, 40, 20, 25, 11, 33, 42, 5, 2, 8, 24, 22, 17,
  0, 30, 19, 35, 29, 8, 17]

theorem r9HighLeading : leading r9HighF r9HighG 47 122 24 40 = true := by decide
theorem r9HighBlock0 : block r9HighF r9HighG r9HighURev r9HighVRev 47 122 0 26 = true := by decide
theorem r9HighBlock1 : block r9HighF r9HighG r9HighURev r9HighVRev 47 122 26 26 = true := by decide
theorem r9HighBlock2 : block r9HighF r9HighG r9HighURev r9HighVRev 47 122 52 26 = true := by decide
theorem r9HighBlock3 : block r9HighF r9HighG r9HighURev r9HighVRev 47 122 78 26 = true := by decide
theorem r9HighBlock4 : block r9HighF r9HighG r9HighURev r9HighVRev 47 122 104 26 = true := by decide
theorem r9HighBlock5 : block r9HighF r9HighG r9HighURev r9HighVRev 47 122 130 26 = true := by decide
theorem r9HighBlock6 : block r9HighF r9HighG r9HighURev r9HighVRev 47 122 156 13 = true := by decide

def r9LowF : List Nat := [
  21, 39, 9, 37, 33, 31, 15, 23, 35]

def r9LowG : List Nat := [
  23, 10, 25, 26, 26, 10, 14, 38, 10, 38, 16, 14, 32, 28, 30, 23, 13, 30, 23, 3,
  25]

def r9LowURev : List Nat := [
  35, 18, 1, 11, 42, 16, 25, 29, 28, 17, 32, 6, 24, 25, 35, 18, 9, 32, 8, 17]

def r9LowVRev : List Nat := [
  37, 19, 9, 11, 15, 28, 1, 35]

theorem r9LowLeading : leading r9LowF r9LowG 8 20 16 31 = true := by decide
theorem r9LowBlock0 : block r9LowF r9LowG r9LowURev r9LowVRev 8 20 0 26 = true := by decide
theorem r9LowBlock1 : block r9LowF r9LowG r9LowURev r9LowVRev 8 20 26 2 = true := by decide

-- Each product has degree below the sum of the two checked degrees.
end ERK12.FiveHeadProperDegreeDrop
