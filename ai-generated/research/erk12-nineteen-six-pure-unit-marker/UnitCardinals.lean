module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.UnitCardinals

def prime : Int := 181

def residues : List Int := [52, 81, 91, 101, 130]

def synthetic (a : Int) : Int × Int × Int × Int × Int :=
  let q4 := (132 : Int)
  let q3 := (-330 + a * q4) % prime
  let q2 := (300 + a * q3) % prime
  let q1 := (-120 + a * q2) % prime
  let q0 := (20 + a * q1) % prime
  (q4, q3, q2, q1, q0)

def rootAndDerivative (a : Int) : Int × Int :=
  let (q4, q3, q2, q1, q0) := synthetic a
  ((-1 + a * q0) % prime, ((((q4 * a + q3) * a + q2) * a + q1) * a + q0) % prime)

def clearedIntegralAtUnit (a : Int) : Int :=
  let (q4, q3, q2, q1, q0) := synthetic a
  (10 * q4 + 12 * q3 + 15 * q2 + 20 * q1 + 30 * q0) % prime

theorem splitSimple : residues.all (fun a =>
    (rootAndDerivative a).1 == 0 && (rootAndDerivative a).2 != 0 &&
    a != 0 && a != 1) = true := by decide

theorem nonzeroClearedIntegrals : residues.all
    (fun a => clearedIntegralAtUnit a != 0) = true := by decide

theorem chronologyPartition (r m : Nat) :
    m + 3 ≤ r ∨ m + 2 = r ∨ m + 1 = r ∨ m = r ∨ r + 1 ≤ m := by
  omega

theorem protectedCompletionAndTwoEndpointSteps
    (r n j : Nat) (hBudget : 6 + r ≤ n) (hBefore : j + 2 ≤ r) :
    5 + j + 1 ≤ n ∧ 5 + j + 2 ≤ n := by
  omega

theorem allCommonOutputPolynomialIsOverdetermined (r t d n : Nat)
    (hCount : 6 + r ≤ n) (hDegree : d + t ≤ 5 + r) : d < n - t := by
  omega

end RKCert.Research.ERK12.UnitCardinals
