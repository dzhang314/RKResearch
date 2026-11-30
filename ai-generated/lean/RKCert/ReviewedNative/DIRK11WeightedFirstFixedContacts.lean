module

/-! Scale-free contact and actual same-clock continuation identities. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstFixedContacts
open Lean.Grind
variable {R : Type} [CommRing R]

theorem true_zero_clock_factor (p mu : R) :
    (2*p*mu)*(-mu-1)+10*(2*p+3)*mu^2 =
      2*mu*((9*p+15)*mu-p) := by grind

theorem actual_fifth_cancellation (a g pb t d u C : R) :
    (pb+a^2*t+a^2*d*u+C)+a^2*(g-pb-t-d*u) =
      (1-a^2)*pb+a^2*g+C := by grind

theorem same_clock_two_slopes (a B C dr tr : R)
    (hB : B=tr+dr) (hC : C=dr*B) :
    B*(B-tr)-C=0 ∧ (1-a^2)*tr+a^2*B-(B+(a^2-1)*dr)=0 := by
  constructor
  · rw [hC,hB]; grind
  · rw [hB]; grind

end RKResearch.DIRK11WeightedFirstFixedContacts
#print axioms RKResearch.DIRK11WeightedFirstFixedContacts.true_zero_clock_factor
#print axioms RKResearch.DIRK11WeightedFirstFixedContacts.actual_fifth_cancellation
#print axioms RKResearch.DIRK11WeightedFirstFixedContacts.same_clock_two_slopes
