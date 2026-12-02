module

public import Init

/-! Two finite literal specialization controls for the original-field fourth pencil. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdRegularFourthPencil
theorem roots151 : (5+100)%151 = 105 ∧ (5*100)%151 = 47 ∧ (25*145)%151 = 1 := by decide
theorem minors151 : (32*118)%151 = 1 ∧ (148*50)%151 = 1 ∧ (119*33)%151 = 1 ∧ (3*101)%151 = 1 := by decide
theorem roots383 : (201+284)%383 = 102 ∧ (201*284)%383 = 17 ∧ (165*65)%383 = 1 := by decide
theorem minors383 : (377*319)%383 = 1 ∧ (131*345)%383 = 1 ∧ (6*64)%383 = 1 ∧ (252*38)%383 = 1 := by decide
end RKCert.Portable.SDIRK9ThirdRegularFourthPencil
end
