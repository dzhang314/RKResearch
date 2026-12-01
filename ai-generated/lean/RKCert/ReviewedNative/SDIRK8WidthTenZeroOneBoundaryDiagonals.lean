module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenZeroOneBoundaryDiagonals

theorem localJacobianUnits :
    (24928 * 66325 : Nat) % 100003 = 1 ∧
    (48931 * 10256 : Nat) % 100267 = 1 ∧
    (63207 * 13157 : Nat) % 100267 = 1 ∧
    (78369 * 90818 : Nat) % 100537 = 1 := by decide

theorem boundaryEmbeddingCounts :
    79 + 575 + 87 + 705 = 1446 ∧
    (2+1+33+3) + (4+2+160+15) + (2+0+31+4) + (2+0+158+27) = 444 := by decide

end RKCert.Portable.SDIRK8WidthTenZeroOneBoundaryDiagonals

#print axioms RKCert.Portable.SDIRK8WidthTenZeroOneBoundaryDiagonals.localJacobianUnits

#print axioms RKCert.Portable.SDIRK8WidthTenZeroOneBoundaryDiagonals.boundaryEmbeddingCounts
