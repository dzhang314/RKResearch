module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenNoNegativeValuation

theorem supportMultiplicity : 12 * (5 + 2*2 + 3*2) +
    3 * (1+14) + 3*15 = 270 := by decide

theorem firstNonzeroPOrders : ([12,2,16,16,16,16] : List Nat).max? = some 16 := by decide

theorem rationalSlopeDenominators : Nat.gcd 786433 (2*3*4*5*8*22*262) = 1 := by decide

end RKCert.Portable.SDIRK8WidthTenNoNegativeValuation
#print axioms RKCert.Portable.SDIRK8WidthTenNoNegativeValuation.supportMultiplicity
#print axioms RKCert.Portable.SDIRK8WidthTenNoNegativeValuation.firstNonzeroPOrders
#print axioms RKCert.Portable.SDIRK8WidthTenNoNegativeValuation.rationalSlopeDenominators
