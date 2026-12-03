module

public import RKCert.ReviewedNative.SDIRK8AcceleratedPaidTrace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Sliding a clock across a strict scalar integration gives two
unshifted integrations. This identity is used for paid sandwiches,
not asserted as a commutator identity of the original tableau. -/
namespace RKResearch.Certified.Graded.DepthEight.Accelerated
open ShiftedWords CubicReads
variable {K : Type*} [Field K] [CharZero K]

private theorem shift_rightward (g : K) (p q : Letter K) (v : List (Letter K)) :
    model (p::q::.hop g::.hop g::.mark 0::v) 1 -
      model (p::q::.hop g::.mark 0::.hop g::v) 1 =
    model (p::q::.hop g::.hop g::.hop g::v) 1 +
      2*g*model (p::q::.hop g::.hop g::v) 1 + g^2*model (p::q::.hop g::v) 1 := by
  cases p
  all_goals cases q
  all_goals norm_num [model]
  all_goals ring

theorem trace_slide_right (g t u : K) :
    trace g t u [.hop g,.hop g,.mark 0]-trace g t u [.hop g,.mark 0,.hop g]=
      trace g t u [.hop g,.hop g,.hop g]+2*g*trace g t u [.hop g,.hop g]+g^2*trace g t u [.hop g] := by
  unfold trace
  simp only [frontMark,twiceHop,List.cons_append,List.nil_append]
  linear_combination
    ((-slope g u)*slope g t)*shift_rightward g (.hop g) (.mark (g+t)) (dualMark g u) +
    (slope g u*feedCoefficient g t)*shift_rightward g (.hop g) (.hop g) (dualMark g u) -
    (feedCoefficient g u*slope g t)*shift_rightward g (.hop g) (.mark (g+t)) [.hop g,.hop g] +
    (feedCoefficient g u*feedCoefficient g t)*shift_rightward g (.hop g) (.hop g) [.hop g,.hop g]

end RKResearch.Certified.Graded.DepthEight.Accelerated
