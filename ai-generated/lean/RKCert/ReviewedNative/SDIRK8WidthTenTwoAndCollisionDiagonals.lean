module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenTwoAndCollisionDiagonals

theorem localJacobianUnits :
    (16139 * 9593 : Nat) % 100403 = 1 ∧
    (97579 * 5744 : Nat) % 100537 = 1 ∧
    (52470 * 99132 : Nat) % 100003 = 1 ∧
    (68493 * 91581 : Nat) % 100151 = 1 ∧
    (91733 * 47970 : Nat) % 100003 = 1 ∧
    (12622 * 33207 : Nat) % 100537 = 1 := by decide

theorem boundaryEmbeddingCounts :
    75 + 563 + 70 + 180 + 284 + 728 = 1900 ∧
    (2+0+35+6) + (0+0+141+42) + (1+0+23+12) + (1+0+53+22) + (1+1+57+11) + (3+1+113+19) = 544 := by decide

end RKCert.Portable.SDIRK8WidthTenTwoAndCollisionDiagonals

#print axioms RKCert.Portable.SDIRK8WidthTenTwoAndCollisionDiagonals.localJacobianUnits

#print axioms RKCert.Portable.SDIRK8WidthTenTwoAndCollisionDiagonals.boundaryEmbeddingCounts
