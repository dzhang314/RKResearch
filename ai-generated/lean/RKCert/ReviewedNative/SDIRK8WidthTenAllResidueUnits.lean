module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenAllResidueUnits

theorem nonlinearFieldAccounting :
    ([2,4,6,15,20,23] : List Nat).sum = 70 ∧
    1 + 7 + 12 + 70 = 90 := by decide

theorem finitePairAccounting : 6 + 18 = 24 := by decide

theorem endpointHeight (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 786433 ∣ a ∨ 786433 ∣ b) :
    786433 ≤ a.natAbs ∨ 786433 ≤ b.natAbs := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    subst a
    rw [Int.natAbs_mul]
    change 786433 ≤ 786433 * k.natAbs
    have q : k.natAbs ≠ 0 := by omega
    omega
  · right
    subst b
    rw [Int.natAbs_mul]
    change 786433 ≤ 786433 * k.natAbs
    have q : k.natAbs ≠ 0 := by omega
    omega

end RKCert.Portable.SDIRK8WidthTenAllResidueUnits
#print axioms RKCert.Portable.SDIRK8WidthTenAllResidueUnits.nonlinearFieldAccounting
#print axioms RKCert.Portable.SDIRK8WidthTenAllResidueUnits.finitePairAccounting
#print axioms RKCert.Portable.SDIRK8WidthTenAllResidueUnits.endpointHeight
