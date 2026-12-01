module

public import Init

/-! Coefficient signs of the signed divided difference and the actual finite fibre norm receipts. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticSharedSeventhArithmeticEnds
def ind (z : Bool) : Int := if z then 1 else 0
def coeffBlock (i j l : Nat) : Bool :=
  ind (l < j) - ind (l < i) == ind (i ≤ l) - ind (j ≤ l)
theorem signedWronskianMonomials :
    (List.range 5).all (fun i => (List.range 9).all (fun j =>
      (List.range 13).all (fun l => coeffBlock i j l))) = true := by decide
def normUnit (p w i a : Nat) : Bool :=
  decide (1 < p ∧ 0 < w ∧ w < p ∧ 0 < i ∧ i < p ∧ w*i=1+p*a)
theorem D0 : normUnit 1013 21 193 4 = true := by decide
theorem D1 : normUnit 1013 518 925 473 = true := by decide
theorem D2 : normUnit 1013 169 6 1 = true := by decide
theorem D3 : normUnit 1013 937 973 900 = true := by decide
theorem D4 : normUnit 1013 338 3 1 = true := by decide
theorem D5 : normUnit 1013 333 651 214 = true := by decide
theorem J0 : normUnit 1129 553 49 24 = true := by decide
theorem J1 : normUnit 1129 744 217 143 = true := by decide
theorem J10 : normUnit 1129 861 931 710 = true := by decide
theorem J11 : normUnit 1129 317 463 130 = true := by decide
theorem J12 : normUnit 1129 128 344 39 = true := by decide
theorem J13 : normUnit 1129 647 869 498 = true := by decide
theorem J2 : normUnit 1129 693 883 542 = true := by decide
theorem J3 : normUnit 1129 93 607 50 = true := by decide
theorem J4 : normUnit 1129 884 341 267 = true := by decide
theorem J5 : normUnit 1129 223 1048 207 = true := by decide
theorem J6 : normUnit 1129 701 488 303 = true := by decide
theorem J7 : normUnit 1129 605 683 366 = true := by decide
theorem J8 : normUnit 1129 288 1031 263 = true := by decide
theorem J9 : normUnit 1129 1093 784 759 = true := by decide
theorem R0 : normUnit 1009 348 519 179 = true := by decide
theorem R1 : normUnit 1009 946 16 15 = true := by decide
theorem R2 : normUnit 1009 967 24 23 = true := by decide
theorem R3 : normUnit 1009 976 214 207 = true := by decide
theorem R4 : normUnit 1009 213 919 194 = true := by decide
end RKCert.Portable.SDIRK8AffineQuinticSharedSeventhArithmeticEnds
end
