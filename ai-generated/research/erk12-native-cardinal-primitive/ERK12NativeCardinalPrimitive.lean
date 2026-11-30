module
public import ERK12NativeCardinalPairBezout
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Literal anchored quintic chosen by the omitted unscaled model root g.
No normalization by a derivative is required for its forward primitive. -/
def cardinalInput (g : K) : K[X] :=
  let s := 132*g
  monomial 1 (cardinalQ0 s)+monomial 2 (132*cardinalQ1 s)+
    monomial 3 (132^2*cardinalQ2 s)+monomial 4 (132^3*cardinalQ3 s)+monomial 5 (132^4)

theorem cardinal_input_anchored (g : K) : (cardinalInput g).eval 0=0 := by
  simp [cardinalInput]

theorem scaled_clock_D_from_original (x : K) :
    monicScaledClockD (132*x)=(132:K)^4*originalLobattoClockD x := by
  simp only [monicScaledClockD,originalLobattoClockD]
  ring

private theorem cardinal_input_factor_value (g t : K) :
    ((132:K)*t-132*g)*(cardinalInput g).eval t=
      t*(monicScaledClockD (132*t)-monicScaledClockD (132*g)) := by
  simp only [cardinalInput,eval_add,eval_monomial,monicScaledClockD,
    cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3]
  ring

/-- The literal anchored cardinal vanishes at every other model root. -/
theorem cardinal_input_other_zero (g t : K) (distinct : t≠g)
    (hg : originalLobattoClockD g=0) (ht : originalLobattoClockD t=0) :
    (cardinalInput g).eval t=0 := by
  have rep := cardinal_input_factor_value g t
  rw [scaled_clock_D_from_original,scaled_clock_D_from_original,ht,hg,mul_zero,sub_self,
    mul_zero,←mul_sub] at rep
  exact (mul_eq_zero.mp rep).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr distinct))

private theorem cardinal_primitive_scaled (g t : K) :
    (420:K)*132^2*(primitive (cardinalInput g)).eval t=clearedCardinalPair (132*g) (132*t) := by
  simp only [cardinalInput,map_add,primitive_monomial,eval_add,eval_monomial,
    clearedCardinalPair,reducedCardinalPair,Nat.cast_ofNat,Nat.reduceAdd]
  field_simp
  <;> ring

/-- Both the literal diagonal and the necessary off-diagonal
primitive entries are nonzero on the true fixed grid. -/
theorem cardinal_input_primitive_nonzero (g t : K) (hg : originalLobattoClockD g=0)
    (ht : originalLobattoClockD t=0) : (primitive (cardinalInput g)).eval t≠0 := by
  have s : monicScaledClockD (132*g)=0 := by rw [scaled_clock_D_from_original,hg,mul_zero]
  have a : monicScaledClockD (132*t)=0 := by rw [scaled_clock_D_from_original,ht,mul_zero]
  have finite := cleared_cardinal_pair_nonzero s a
  intro actual
  apply finite
  rw [←cardinal_primitive_scaled,actual,mul_zero]

#print axioms cardinal_input_other_zero
#print axioms cardinal_input_primitive_nonzero

end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
