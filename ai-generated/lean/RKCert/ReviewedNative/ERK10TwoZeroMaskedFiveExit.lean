module

public import Init

/-! Scalar receipt only. The nearby exact replay computes these tables as two
integer resultants and their Bezout multipliers mod 101, in ascending order. -/

@[expose] public section
namespace RKCert.ReviewedNative.ERK10TwoZeroMaskedFiveExit

set_option maxRecDepth 30000
set_option maxHeartbeats 0
def r : List Nat := [51, 62, 44, 96, 85, 26, 75, 52, 56, 31, 56, 3, 80, 29, 37, 50, 3, 71, 29, 2, 88, 14, 19, 50, 41, 67, 85, 13, 85, 76, 67, 21, 59, 40]
def s : List Nat := [73, 52, 96, 81, 54, 74, 13, 0, 86, 29, 47, 44, 64, 56, 96, 71, 34, 57, 32, 87, 60, 14, 23, 76, 88, 74, 25, 72, 30, 96, 74, 9, 28, 75, 65, 27, 89, 5, 34, 37, 92, 46, 72, 7, 86, 86, 65, 24, 69, 25, 64, 60, 47, 64, 73, 34, 22, 26, 55, 38, 41, 50, 40, 83, 11, 71, 14]
def e : List Nat := [68, 1, 32, 30, 83, 41, 62, 54, 19, 44, 20, 1, 94, 76, 69, 100, 83, 11, 6, 51, 74, 26, 79, 61, 80, 53, 17, 65, 44, 45, 40, 16, 61, 68, 60, 39, 49, 34, 34, 73, 59, 79, 90, 88, 74, 54, 8, 4, 11, 66, 42, 83, 99, 91, 79, 61, 68, 57, 80, 90, 63, 81, 50, 50, 79, 7]
def g : List Nat := [12, 34, 48, 74, 68, 66, 61, 22, 27, 33, 74, 38, 62, 27, 68, 43, 3, 65, 31, 75, 42, 57, 10, 47, 78, 89, 97, 40, 60, 17, 79, 41, 81]

def conv (a b : List Nat) (n : Nat) : Nat :=
  ((List.range (n+1)).foldl (fun acc i => acc + a[i]?.getD 0 * b[n-i]?.getD 0) 0) % 101

theorem degreeGuards : r.length = 34 ∧ s.length = 67 ∧ r[33]?.getD 0 ≠ 0 ∧ s[66]?.getD 0 ≠ 0 := by decide
theorem bezout101 :
    (List.range 99).all (fun n =>
      (conv e r n + conv g s n) % 101 == (if n == 0 then 1 else 0)) = true := by decide
theorem degreeLimit : e.length+r.length-1 ≤ 99 ∧ g.length+s.length-1 ≤ 99 := by decide

#print axioms bezout101
end RKCert.ReviewedNative.ERK10TwoZeroMaskedFiveExit
