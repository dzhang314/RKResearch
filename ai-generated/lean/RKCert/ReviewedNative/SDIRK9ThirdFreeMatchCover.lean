module

public import Init

/-! Finite double-match units and exact degree arithmetic, not a native physical reduction. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdFreeMatchCover
def product (p : Nat) (v : List Nat) := v.foldl (fun a b => a*b%p) 1
theorem double233 : product 233 [96, 105, 30, 59, 37, 132, 211, 20, 114, 92, 108, 217] ≠ 0 := by decide
theorem cover233_0 : 4 * (13 + 14 : Nat) - 16 = 92 ∧ ([1, 3, 19, 27] : List Nat).sum = 50 := by decide
theorem cover233_1 : 4 * (13 + 14 : Nat) - 16 = 92 ∧ ([1, 14, 16, 19] : List Nat).sum = 50 := by decide
theorem cover233_2 : 4 * (13 + 14 : Nat) - 16 = 92 ∧ ([1, 1, 1, 2, 4, 18, 23] : List Nat).sum = 50 := by decide
theorem cover233_3 : 4 * (16 + 18 : Nat) - 16 = 120 ∧ ([1, 69] : List Nat).sum = 70 := by decide
theorem cover233_4 : 4 * (9 + 8 : Nat) - 16 = 52 ∧ ([6, 24] : List Nat).sum = 30 := by decide
theorem double1009 : product 1009 [421, 667, 924, 597, 394, 346, 672, 784, 219, 433, 636, 395] ≠ 0 := by decide
theorem cover1009_0 : 4 * (13 + 14 : Nat) - 16 = 92 ∧ ([1, 5, 44] : List Nat).sum = 50 := by decide
theorem cover1009_1 : 4 * (13 + 14 : Nat) - 16 = 92 ∧ ([1, 8, 12, 13, 16] : List Nat).sum = 50 := by decide
theorem cover1009_2 : 4 * (13 + 14 : Nat) - 16 = 92 ∧ ([2, 13, 17, 18] : List Nat).sum = 50 := by decide
theorem cover1009_3 : 4 * (16 + 18 : Nat) - 16 = 120 ∧ ([2, 68] : List Nat).sum = 70 := by decide
theorem cover1009_4 : 4 * (9 + 8 : Nat) - 16 = 52 ∧ ([30] : List Nat).sum = 30 := by decide
end RKCert.Portable.SDIRK9ThirdFreeMatchCover
end
