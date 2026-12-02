module

public import Init

/-! Small arithmetic controls for the two complete residue reconstructions.
The signed-vector identity and the original-field contradiction are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedCubicVisible
theorem marked233 : ((189 : Nat)^3 + 3*189 + 4)%233 = (6*189^2)%233 := by decide
theorem simple233 : ((3*189^2+3 : Nat)%233 != (12*189)%233) = true := by decide
theorem guards233 : ((123*174*69 : Nat)%233 != 0) = true := by decide
theorem second233 : (((14+233-129 : Nat)%233 != 129) && (129 != (3*85)%233)) = true := by decide
theorem marked65537 : ((46397 : Nat)^3 + 3*46397 + 4)%65537 = (6*46397^2)%65537 := by decide
theorem simple65537 : ((3*46397^2+3 : Nat)%65537 != (12*46397)%65537) = true := by decide
theorem guards65537 : ((24271*52534*53314 : Nat)%65537 != 0) = true := by decide
theorem second65537 : (((7006+65537-25683 : Nat)%65537 != 25683) && (25683 != (3*3669)%65537)) = true := by decide
end RKCert.Portable.SDIRK9ThirdSignedCubicVisible
end
