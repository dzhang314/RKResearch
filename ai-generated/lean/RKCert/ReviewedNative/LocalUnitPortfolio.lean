module

public import Mathlib.Data.Int.GCD
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

namespace RKResearch

/-- If the gcd of two integer denominators is invertible in a local
coefficient ring, then at least one of the two denominators is invertible. -/
theorem local_unit_of_gcd (R : Type*) [CommRing R] [IsLocalRing R]
    (a b : Nat) (h : IsUnit ((Nat.gcd a b : Nat) : R)) :
    IsUnit (a : R) ∨ IsUnit (b : R) := by
  have hbez : ((Nat.gcd a b : Nat) : R) =
      (a : R) * (Nat.gcdA a b : R) + (b : R) * (Nat.gcdB a b : R) := by
    simpa only [map_add, map_mul, Int.cast_natCast, Int.coe_castRingHom]
      using congrArg (Int.castRingHom R) (Nat.gcd_eq_gcd_ab a b)
  rw [hbez] at h
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h | h
  · exact Or.inl (isUnit_of_dvd_unit ⟨_, rfl⟩ h)
  · exact Or.inr (isUnit_of_dvd_unit ⟨_, rfl⟩ h)

/-- Combine two localization witnesses in a local coefficient ring. This
does not assert descent over a ring having more than one maximal ideal. -/
theorem local_portfolio_of_gcd (R : Type*) [CommRing R] [IsLocalRing R]
    (a b : Nat) (h : IsUnit ((Nat.gcd a b : Nat) : R)) {claim : Prop}
    (left : IsUnit (a : R) → claim) (right : IsUnit (b : R) → claim) : claim :=
  (local_unit_of_gcd R a b h).elim left right


namespace DIRK12LocalPortfolio

def oldDen : Nat := 5039374016687003004211200
def lateDen : Nat := 305807018854790483872181066130341843227387048188860965113227892651768838898370130289730196180785553599791721930486639649759737965925430833940328649622200000000000
def sharedSmooth : Nat := 83650923417600

theorem shared_smooth_divides_factorial_cube :
    sharedSmooth ∣ (Nat.factorial 12)^3 := by decide +kernel

theorem denominator_gcd :
    Nat.gcd oldDen lateDen = sharedSmooth * (13 * 17 * 23) := by decide +kernel

/-- The two published rational denominator choices suffice in any local ring
where the remaining three exceptional primes and 12! are units.
This theorem concerns denominators, not the literal tableau replays. -/
theorem one_denominator_is_unit (R : Type*) [CommRing R] [IsLocalRing R]
    (hF : IsUnit (Nat.factorial 12 : R)) (hP : IsUnit (13 * 17 * 23 : R)) :
    IsUnit (oldDen : R) ∨ IsUnit (lateDen : R) := by
  apply local_unit_of_gcd R oldDen lateDen
  have hs : IsUnit (sharedSmooth : R) := isUnit_of_dvd_unit
    (Nat.cast_dvd_cast (α := R) shared_smooth_divides_factorial_cube)
    (by simpa only [Nat.cast_pow] using hF.pow 3)
  rw [denominator_gcd, Nat.cast_mul]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hs.mul hP

end DIRK12LocalPortfolio

end RKResearch

#print axioms RKResearch.local_portfolio_of_gcd

#print axioms RKResearch.DIRK12LocalPortfolio.one_denominator_is_unit
