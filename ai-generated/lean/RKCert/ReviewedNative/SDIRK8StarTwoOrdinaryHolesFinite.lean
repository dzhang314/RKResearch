module

public import Init

/-! Finite receipt at (193, 88). The star two-hole packet rebuilds these
coefficient arrays by two independent algorithms. This file checks their
degrees, leading coefficients and complete Bézout identity; it does not
formalize the chronological or characteristic-zero resultant bridge. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarTwoOrdinaryHoles

-- BEGIN LEAN TWO-HOLE VECTORS
def f : List Nat := [152, 90, 120, 28, 100, 144, 8, 165, 75, 30, 157, 186, 10, 147, 52, 114, 140, 185, 104, 97, 129, 150, 178, 12, 61, 44, 68]
def q : List Nat := [105, 144, 60, 179, 135, 180, 36, 52, 137, 109, 90, 136, 169, 40, 63, 30, 20, 90, 53, 169, 34, 62, 180, 91, 32, 131, 17, 176, 166, 142, 151, 35, 48, 108, 152, 97, 166, 38, 10, 158, 84, 14, 154, 37, 191, 140, 167, 179, 188, 124, 62, 72, 16, 26, 34, 139, 189, 61, 94, 130, 189, 38, 137, 18, 72, 45, 59, 177, 188, 31, 163, 119, 154, 62, 67, 150, 138, 123, 98]
def a : List Nat := [61, 27, 107, 46, 188, 53, 6, 137, 75, 114, 160, 94, 31, 10, 171, 91, 58, 102, 7, 61, 171, 14, 27, 160, 94, 57, 136, 15, 169, 104, 178, 189, 113, 124, 101, 169, 37, 165, 4, 105, 109, 113, 150, 189, 187, 164, 185, 156, 87, 24, 146, 189, 98, 109, 110, 148, 13, 1, 37, 18, 37, 7, 94, 159, 160, 8, 142, 126, 29, 118, 49, 168, 150, 124, 179, 31, 148, 174]
def b : List Nat := [90, 94, 59, 80, 131, 169, 94, 50, 169, 80, 142, 47, 82, 135, 120, 30, 20, 81, 60, 132, 90, 165, 48, 19, 97, 25]
-- END LEAN TWO-HOLE VECTORS

private def get (P : List Nat) (i : Nat) : Nat := P[i]?.getD 0

-- Rowwise modular addition keeps the kernel check small.
private def plus : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y)%193 :: plus xs ys

private def polyMul (xs : List Nat) (ys : List Nat) : List Nat :=
  xs.foldr (fun x acc => plus (ys.map (fun y => x*y%193)) (0 :: acc)) []

theorem fixedGap : (88^3+2) % 193 = (4*88^2+88) % 193 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem completeResultantReceipt :
    f.length = 27 ∧ q.length = 79 ∧ get f 26 = 68 ∧ get q 78 = 98 ∧
      a.length = 78 ∧ b.length = 26 ∧
      plus (polyMul f a) (polyMul q b) = 1 :: List.replicate 103 0 := by
  decide

#print axioms fixedGap
#print axioms completeResultantReceipt
end RKCert.Portable.SDIRK8StarTwoOrdinaryHoles
