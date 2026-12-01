module
public import Init

@[expose] public section

namespace ERK12.FiveHeadZeroNinthTap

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

def r22F : List Nat := [
  6, 21, 35, 34, 21, 27, 20, 22, 28, 7, 1, 4, 23, 40, 35, 20, 11, 25, 2, 13,
  42, 41, 14, 25, 39, 34, 6, 4, 8, 6, 25, 28, 40, 39, 18, 14, 8, 13, 27, 17,
  24, 41, 9, 16, 17, 38, 6, 22, 10, 30, 14, 42, 3, 28, 11, 39, 36, 19, 3, 5,
  1, 3, 18, 2, 9, 33, 42, 40, 24, 41, 21, 5, 39, 28, 30, 29, 35, 26, 36, 25,
  8, 28, 4, 15]

def r22G : List Nat := [
  39, 27, 6, 8, 36, 7, 28, 39, 26, 4, 36, 33, 11, 9, 40, 39, 38, 22, 14, 15,
  40, 37, 38, 4, 13, 14, 6, 21, 42, 16, 16, 34, 22, 8, 26, 11, 39, 5, 2, 21,
  10, 20, 16, 6, 15, 6, 20, 5, 15, 42, 4, 11, 17, 37, 25, 34, 5, 14, 18, 27,
  40, 10, 10, 30, 2, 11, 13, 42, 10, 1, 26, 26, 42, 29, 5, 21, 11, 15, 11, 15,
  12, 35, 20, 5, 11, 0, 12, 40, 3, 19, 28, 2, 23, 16, 3, 15, 15, 42, 33, 24,
  15, 4, 7, 36, 8, 27, 14, 15, 23, 40, 23, 35, 17, 23, 3, 28, 30, 39, 2, 8,
  38, 35, 9, 22, 5, 16, 36, 33, 13, 17, 14, 27, 3, 32, 24, 4, 23, 28, 26, 3,
  27, 25, 19, 0, 41, 9, 3, 18, 9, 11, 19, 30, 15, 27, 21, 34, 8, 36, 32, 17,
  19, 10, 18, 20, 6, 15, 33, 14, 28, 4, 40, 34, 0, 28, 28, 1, 26, 32, 37, 28,
  16, 10, 5, 4, 37, 36, 8, 1, 26, 4, 42, 21, 2, 35, 34, 7, 10, 40, 31, 24,
  29, 30, 39, 6, 9, 12, 35, 20, 11, 2, 18, 29, 31, 7, 32, 5, 16, 33, 25, 19,
  22, 32, 2, 36, 27, 7, 33, 37, 1]

def r22URev : List Nat := [
  9, 21, 41, 27, 37, 1, 21, 25, 7, 26, 8, 30, 5, 24, 28, 31, 29, 27, 14, 6,
  24, 42, 23, 39, 8, 11, 34, 2, 4, 9, 10, 42, 21, 3, 6, 30, 39, 16, 16, 24,
  0, 1, 32, 32, 17, 6, 24, 31, 24, 35, 13, 39, 20, 40, 25, 21, 27, 8, 17, 17,
  6, 15, 38, 5, 11, 26, 5, 35, 31, 40, 9, 2, 37, 36, 10, 29, 32, 31, 18, 33,
  19, 0, 19, 23, 37, 19, 6, 28, 10, 3, 25, 14, 18, 5, 38, 19, 23, 0, 42, 27,
  11, 14, 17, 24, 1, 4, 4, 21, 21, 31, 14, 15, 7, 17, 41, 26, 35, 35, 1, 14,
  27, 40, 15, 1, 35, 19, 2, 31, 32, 16, 3, 39, 17, 16, 4, 9, 42, 19, 37, 38,
  12, 9, 20, 21, 8, 17, 29, 33, 17, 23, 35, 41, 16, 23, 17, 0, 10, 42, 19, 16,
  39, 28, 7, 25, 22, 16, 14, 37, 10, 3, 33, 19, 41, 40, 13, 31, 32, 7, 37, 5,
  41, 30, 32, 26, 15, 30, 26, 13, 12, 18, 11, 11, 17, 4, 40, 22, 30, 30, 34, 28,
  28, 9, 12, 10, 37, 40, 33, 19, 12, 20, 18, 6, 37, 18, 9, 38, 24, 13, 0, 29,
  30, 24, 39, 8, 39, 2, 13, 7]

def r22VRev : List Nat := [
  37, 0, 21, 14, 15, 9, 7, 20, 9, 14, 22, 4, 20, 32, 16, 40, 29, 6, 5, 37,
  25, 27, 23, 29, 14, 30, 28, 7, 29, 17, 34, 3, 4, 28, 38, 32, 24, 23, 33, 6,
  29, 18, 14, 20, 8, 18, 4, 31, 33, 9, 30, 14, 20, 15, 19, 36, 2, 23, 16, 25,
  18, 12, 13, 12, 42, 14, 5, 36, 3, 29, 35, 26, 22, 34, 4, 4, 11, 18, 14, 8,
  17, 26, 21]

theorem r22Leading : leading r22F r22G 83 228 23 1 = true := by decide
theorem r22Block0 : block r22F r22G r22URev r22VRev 83 228 0 24 = true := by decide
theorem r22Block1 : block r22F r22G r22URev r22VRev 83 228 24 24 = true := by decide
theorem r22Block2 : block r22F r22G r22URev r22VRev 83 228 48 24 = true := by decide
theorem r22Block3 : block r22F r22G r22URev r22VRev 83 228 72 24 = true := by decide
theorem r22Block4 : block r22F r22G r22URev r22VRev 83 228 96 24 = true := by decide
theorem r22Block5 : block r22F r22G r22URev r22VRev 83 228 120 24 = true := by decide
theorem r22Block6 : block r22F r22G r22URev r22VRev 83 228 144 24 = true := by decide
theorem r22Block7 : block r22F r22G r22URev r22VRev 83 228 168 24 = true := by decide
theorem r22Block8 : block r22F r22G r22URev r22VRev 83 228 192 24 = true := by decide
theorem r22Block9 : block r22F r22G r22URev r22VRev 83 228 216 24 = true := by decide
theorem r22Block10 : block r22F r22G r22URev r22VRev 83 228 240 24 = true := by decide
theorem r22Block11 : block r22F r22G r22URev r22VRev 83 228 264 24 = true := by decide
theorem r22Block12 : block r22F r22G r22URev r22VRev 83 228 288 23 = true := by decide

def r9F : List Nat := [
  30, 25, 42, 8, 3, 37, 11, 21, 10, 24, 36, 4, 29, 41, 20, 36, 18, 17, 41, 20,
  33, 24, 13, 10, 14, 9, 34, 21, 13, 4, 39, 40, 26, 24, 31, 18, 36, 35, 37, 41,
  26, 35, 13, 30, 24, 12, 9, 23, 16, 21, 35, 12, 5, 5, 34, 41, 14, 14, 38, 28,
  37, 35, 4, 29, 8, 14, 10, 31, 32, 3, 1, 10, 5, 39, 24, 1, 9, 40, 12, 20,
  17, 22, 30, 15]

def r9G : List Nat := [
  29, 22, 19, 8, 24, 42, 24, 25, 16, 34, 37, 37, 24, 22, 42, 42, 5, 40, 28, 1,
  42, 24, 25, 1, 10, 19, 29, 26, 7, 32, 31, 21, 37, 35, 24, 41, 41, 2, 26, 29,
  24, 33, 24, 28, 22, 39, 1, 8, 1, 39, 32, 37, 20, 2, 23, 5, 0, 21, 26, 2,
  6, 19, 22, 31, 5, 14, 38, 1, 21, 20, 20, 41, 2, 27, 14, 32, 41, 17, 33, 6,
  14, 41, 6, 26, 36, 16, 36, 7, 22, 35, 35, 26, 25, 21, 11, 18, 19, 28, 0, 3,
  28, 1, 1, 16, 21, 23, 31, 23, 8, 21, 38, 20, 9, 10, 32, 28, 11, 25, 19, 29,
  17, 27, 34, 35, 29, 22, 33, 20, 37, 27, 4, 35, 22, 41, 2, 33, 4, 25, 38, 8,
  27, 26, 11, 2, 36, 41, 25, 37, 12, 26, 4, 26, 16, 2, 9, 13, 18, 32, 39, 21,
  20, 27, 19, 12, 26, 33, 4, 25, 36, 8, 26, 19, 41, 42, 17, 31, 30, 19, 3, 22,
  35, 8, 12, 18, 25, 17, 13, 34, 16, 19, 19, 13, 31, 27, 42, 33, 30, 22, 36, 24,
  19, 33, 30, 14, 20, 11, 12, 16, 32, 15, 29, 37, 26, 37, 27, 33, 13, 2, 38, 37,
  30, 5, 15, 8, 25, 4, 19, 18, 34]

def r9URev : List Nat := [
  23, 41, 36, 34, 37, 24, 34, 42, 17, 13, 29, 10, 19, 24, 8, 28, 1, 19, 35, 0,
  28, 0, 32, 2, 25, 28, 25, 22, 25, 22, 15, 2, 5, 4, 4, 37, 35, 19, 16, 37,
  10, 21, 37, 40, 13, 30, 13, 10, 42, 2, 40, 5, 8, 39, 32, 11, 24, 10, 17, 37,
  23, 0, 16, 19, 36, 26, 20, 32, 6, 17, 23, 3, 4, 17, 34, 8, 38, 17, 26, 5,
  5, 21, 30, 41, 31, 8, 29, 23, 38, 0, 4, 4, 0, 34, 42, 30, 6, 22, 23, 31,
  10, 42, 27, 13, 27, 38, 18, 7, 35, 27, 20, 5, 36, 23, 31, 37, 8, 21, 20, 1,
  35, 30, 3, 39, 14, 31, 27, 12, 10, 8, 34, 10, 9, 30, 0, 33, 37, 29, 2, 22,
  41, 25, 21, 2, 15, 9, 2, 35, 4, 14, 41, 31, 16, 19, 11, 24, 5, 33, 35, 6,
  9, 21, 41, 32, 29, 10, 34, 42, 24, 22, 8, 17, 13, 38, 41, 12, 6, 24, 27, 14,
  42, 29, 42, 6, 30, 29, 7, 10, 0, 13, 33, 32, 0, 0, 18, 29, 15, 2, 32, 39,
  11, 42, 0, 23, 0, 17, 7, 23, 4, 29, 3, 34, 3, 29, 22, 19, 33, 29, 34, 14,
  28, 30, 1, 11, 10, 36, 16, 10]

def r9VRev : List Nat := [
  24, 21, 35, 1, 37, 39, 38, 9, 32, 38, 29, 36, 42, 22, 21, 39, 36, 4, 32, 23,
  30, 22, 20, 4, 6, 3, 23, 26, 35, 35, 14, 36, 9, 12, 25, 13, 40, 9, 22, 18,
  18, 15, 42, 26, 36, 38, 36, 30, 34, 36, 42, 30, 32, 25, 38, 17, 17, 8, 0, 4,
  28, 41, 15, 13, 36, 25, 37, 25, 28, 26, 5, 37, 25, 41, 20, 21, 0, 29, 0, 16,
  30, 37, 6]

theorem r9Leading : leading r9F r9G 83 228 23 19 = true := by decide
theorem r9Block0 : block r9F r9G r9URev r9VRev 83 228 0 24 = true := by decide
theorem r9Block1 : block r9F r9G r9URev r9VRev 83 228 24 24 = true := by decide
theorem r9Block2 : block r9F r9G r9URev r9VRev 83 228 48 24 = true := by decide
theorem r9Block3 : block r9F r9G r9URev r9VRev 83 228 72 24 = true := by decide
theorem r9Block4 : block r9F r9G r9URev r9VRev 83 228 96 24 = true := by decide
theorem r9Block5 : block r9F r9G r9URev r9VRev 83 228 120 24 = true := by decide
theorem r9Block6 : block r9F r9G r9URev r9VRev 83 228 144 24 = true := by decide
theorem r9Block7 : block r9F r9G r9URev r9VRev 83 228 168 24 = true := by decide
theorem r9Block8 : block r9F r9G r9URev r9VRev 83 228 192 24 = true := by decide
theorem r9Block9 : block r9F r9G r9URev r9VRev 83 228 216 24 = true := by decide
theorem r9Block10 : block r9F r9G r9URev r9VRev 83 228 240 24 = true := by decide
theorem r9Block11 : block r9F r9G r9URev r9VRev 83 228 264 24 = true := by decide
theorem r9Block12 : block r9F r9G r9URev r9VRev 83 228 288 23 = true := by decide

-- Each product has degree below the sum of the two checked degrees.
end ERK12.FiveHeadZeroNinthTap
