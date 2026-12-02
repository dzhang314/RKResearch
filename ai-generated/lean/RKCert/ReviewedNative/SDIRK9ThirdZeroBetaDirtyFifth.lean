module

public import Init

/-! Finite unit and determinant receipts for the full second-clock null-feature pencil. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdZeroBetaDirtyFifth
theorem calibration191 : (135 * 133 : Nat) % 191 = 1 := by decide
theorem det191 : (117*67+191*191-162*120 : Nat) % 191 = 50 := by decide
theorem unit191 : (50 * 149 : Nat) % 191 = 1 := by decide
theorem calibration233 : (66 * 173 : Nat) % 233 = 1 := by decide
theorem det233 : (24*10+233*233-42*68 : Nat) % 233 = 180 := by decide
theorem unit233 : (180 * 211 : Nat) % 233 = 1 := by decide
end RKCert.Portable.SDIRK9ThirdZeroBetaDirtyFifth
end
