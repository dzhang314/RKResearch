module
public import ERKNativeTwoClockEventThreshold

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
variable {K : Type*} [DecidableEq K]

/-- At the central cut m=r+3, the cut's genuine residual
capacity allows at most two still unseen common model labels. -/
theorem common_central_unseen_card_le_two
    (J O B : Finset K) {r : ℕ} (openSub : O⊆J)
    (count : O.card+B.card=r+3)
    (cap : (J \ O).Nonempty → B.card+J.card≤r+5) :
    (J \ O).card≤2 := by
  by_contra fail
  have positive : 0<(J \ O).card := by omega
  have room := cap (Finset.card_pos.mp positive)
  have exactDifference := Finset.card_sdiff_of_subset openSub
  have ol := Finset.card_le_card openSub
  omega

/-- If exactly two common labels are still unseen at the central
cut, a strict one-event advance cannot spend a residual event:
it would overrun the next state's output budget without opening
either of the waiting common labels. -/
theorem common_central_two_unseen_forces_opening
    (J O B O' B' : Finset K) {r : ℕ} (openSub : O⊆J)
    (count : O.card+B.card=r+3) (newCount : O'.card+B'.card=r+4)
    (two : (J \ O).card=2)
    (cap : (J \ O').Nonempty → B'.card+J.card≤r+5) :
    O'≠O := by
  intro same
  subst O'
  have live : (J \ O).Nonempty := Finset.card_pos.mp (by omega)
  have room := cap live
  have exactDifference := Finset.card_sdiff_of_subset openSub
  have ol := Finset.card_le_card openSub
  omega

#print axioms common_central_unseen_card_le_two
#print axioms common_central_two_unseen_forces_opening
end RKCert.Endpoint
end
