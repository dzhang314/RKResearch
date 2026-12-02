module

public import Init

/-! Small residue receipts for the signed-zero sink triple; not the RK transfer. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedZeroSinkMatches
def valid (p a s y m d z : Nat) : Bool :=
  (a+s*y)%p == 0 && (d*z)%p == m && s%p != 0 && d%p != 0 && m%p != 0
theorem residue0 : valid 233 162 125 118 95 108 167 = true := by decide
theorem residue1 : valid 1009 282 463 566 174 684 965 = true := by decide
theorem residue2 : valid 65537 36796 48024 15027 21944 34839 24858 = true := by decide
theorem residue3 : valid 786433 347674 601496 38159 223168 679732 755593 = true := by decide
end RKCert.Portable.SDIRK9ThirdSignedZeroSinkMatches
end
