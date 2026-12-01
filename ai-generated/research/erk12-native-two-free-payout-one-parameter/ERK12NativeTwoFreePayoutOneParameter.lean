module
public import ERK12NativeTwoFreeCardinalColumns
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Two distinct free input cardinals cannot both enter the same
one-parameter scalar output line on any four fixed model sites.
The four may include the first newly opened common label. -/
theorem two_distinct_free_cardinal_payouts_not_one_parameter
    (S : Finset K) (four : S.card=4)
    (roots : ∀ x∈S,originalLobattoClockD x=0)
    {a b : K} (ar : originalLobattoClockD a=0) (br : originalLobattoClockD b=0)
    (different : a≠b)
    (z : K→K) (p q : K)
    (pa : ∀ x∈S,(primitive (cardinalInput a)).eval x=z x*p)
    (pb : ∀ x∈S,(primitive (cardinalInput b)).eval x=z x*q) : False := by
  have q0 : q≠0 := by
    intro v
    obtain ⟨x,xm⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    have e := pb x xm
    rw [v,mul_zero] at e
    exact cardinal_input_primitive_nonzero b x br (roots x xm) e
  apply two_literal_cardinal_primitive_columns_independent_on_four S four roots ar br
    different (a:=q) (b:=-p) q0
  intro x xm
  rw [pa x xm,pb x xm]
  ring

#print axioms two_distinct_free_cardinal_payouts_not_one_parameter
end
end RKResearch.Certified.Graded.ERK12
end
