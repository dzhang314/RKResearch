module

public import Init

/-! Original-field nonzero tests specialize to these two complete-place guards. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSourceOnlySum
def det2 (p a b c d : Nat) : Nat := (a*d%p+p-b*c%p)%p
theorem marker191 : (135 : Nat) % 191 ≠ 0 := by decide
theorem mobius191 : det2 191 149 74 181 71 = 50 := by decide
theorem slopes191 : (50 : Nat) % 191 ≠ 0 := by decide
theorem marker233 : (66 : Nat) % 233 ≠ 0 := by decide
theorem mobius233 : det2 233 226 209 143 165 = 180 := by decide
theorem slopes233 : (180 : Nat) % 233 ≠ 0 := by decide
end RKCert.Portable.SDIRK9ThirdSourceOnlySum
end
