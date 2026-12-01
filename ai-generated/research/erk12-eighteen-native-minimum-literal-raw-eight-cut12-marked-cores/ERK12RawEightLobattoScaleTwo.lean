module
public import ERK12NativeCardinalPairBezout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open CardinalPair

variable {K : Type*} [Field K] [CharZero K]

theorem raw_eight_lobatto_reflection_neg (x : K) :
    originalLobattoClockD (1-x) = -originalLobattoClockD x := by
  unfold originalLobattoClockD
  ring

/-- Exact low-degree integer Bézout identity, independent of
ordering or approximate positions of the five admissible roots. -/
theorem raw_eight_lobatto_scale_two_bezout (x : K) :
    (37376-1512000*x+15469440*x^2-50899200*x^3+51870720*x^4)*originalLobattoClockD x+
    (-38293+727800*x-2701920*x^2+3616800*x^3-1620960*x^4)*originalLobattoClockD (2*x) =
      917 := by
  unfold originalLobattoClockD
  ring

theorem raw_eight_lobatto_quiet_new_scale_two
    {a x : K} (aRoot : originalLobattoClockD a=0)
    (donor : x=1 ∨ originalLobattoClockD x=0) :
    a≠2*x := by
  intro eq
  rw [eq] at aRoot
  rcases donor with one|root
  · rw [one,mul_one] at aRoot
    norm_num [originalLobattoClockD] at aRoot
  · have proof := raw_eight_lobatto_scale_two_bezout x
    simp only [root,aRoot,mul_zero,add_zero] at proof
    norm_num at proof

#print axioms raw_eight_lobatto_reflection_neg
#print axioms raw_eight_lobatto_scale_two_bezout
#print axioms raw_eight_lobatto_quiet_new_scale_two

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
