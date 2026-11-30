module

public import Init

/-! Fixed arithmetic gates for the seventeen-stage released-quartic near-candidate.
The identities of the two failed rooted trees with the indicated numerators
are replayed from the physical matrix, independently of this file. -/

@[expose] public section
namespace RKCert.ReviewedNative.DIRK12ReleasedQuarticArithmetic

def factorial12 : Nat := 479001600
def physicalDen : Nat := 115862216497596232131958485811200000

theorem physicalDenPaid : physicalDen ∣ factorial12 ^ 7 := by decide

theorem treeDenominatorsPaid :
    (88985796374882194292736 : Nat) ∣ factorial12 ^ 7 ∧
    (188329727777528453529600 : Nat) ∣ factorial12 ^ 7 := by decide

theorem fixedNumeratorBezout :
    (6850416097404210947 : Int) * 73693400406650707 -
    24200111601969112 * 20860666459781823469 = 1 := by decide

/-- Hence at least one grade-twelve numerator remains nonzero in every
nonzero commutative ring, including rings with zero divisors. -/
theorem noCommonVanishing {R : Type u} [Lean.Grind.CommRing R]
    (h10 : (1 : R) ≠ 0) :
    ¬ ((73693400406650707 : R) = 0 ∧ (20860666459781823469 : R) = 0) := by
  rintro ⟨ha,hb⟩
  apply h10
  calc
    (1 : R) = (6850416097404210947 : R)*73693400406650707 -
      24200111601969112*20860666459781823469 := by grind
    _ = 0 := by rw [ha,hb]; grind

theorem sixUnpaid : ∀ bad ∈ ([13,20753,247,394307,13,20753] : List Nat),
    bad > 1 ∧ Nat.gcd bad factorial12 = 1 := by decide

#print axioms physicalDenPaid
#print axioms treeDenominatorsPaid
#print axioms fixedNumeratorBezout
#print axioms noCommonVanishing
#print axioms sixUnpaid
end RKCert.ReviewedNative.DIRK12ReleasedQuarticArithmetic
