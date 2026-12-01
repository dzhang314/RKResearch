module
public import ERK12WidthEighteenMinimumLiteralRawEightFiveTailMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def rawEightFourthLastRatio (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : K) (i : Fin 18) : K :=
  originalAllowedBlockColumn A b x i*(b i*reflectedClock A i)/
    (b literalRawEightFourthLast18*reflectedClock A literalRawEightFourthLast18)

theorem raw_eight_fourthlast_ratio_selected_clock {x : K}
    (rIn : literalRawEightFourthLast18∈originalAllowedClockPool A b x) (i : Fin 18) :
    rawEightFourthLastRatio A b x i*
      (reflectedClock A i-reflectedClock A literalRawEightFourthLast18)=0 := by
  classical
  by_cases inBlock : i∈originalAllowedClockPool A b x
  · have same : reflectedClock A i=reflectedClock A literalRawEightFourthLast18 := by
      change (1:K)-nodes A i=1-nodes A literalRawEightFourthLast18
      rw [(mem_originalAllowedClockPool.mp inBlock).2,(mem_originalAllowedClockPool.mp rIn).2]
    rw [same,sub_self,mul_zero]
  · unfold rawEightFourthLastRatio originalAllowedBlockColumn
    rw [ite_eq_right inBlock,zero_mul,zero_div,zero_mul]

/-- Read the entire r-clock pool with each optional q,p peer
gated by its original indicator. This does not read a pool
that might have an earlier allowed representative. -/
theorem original_raw_eight_fourthlast_block_sum {x : K}
    (tail : originalAllowedClockPool A b x⊆originalRawEightOffTerminalTail)
    (rIn : literalRawEightFourthLast18∈originalAllowedClockPool A b x)
    (w : Fin 18→K) :
    originalAllowedBlockMass A b x w=w literalRawEightFourthLast18+
      originalAllowedBlockColumn A b x literalRawEightThirdLast18*w literalRawEightThirdLast18+
      originalAllowedBlockColumn A b x penultimate18*w penultimate18 := by
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let P := originalAllowedClockPool A b x
  let χ := originalAllowedBlockColumn A b x
  change (∑ i∈P,w i)=w r+χ q*w q+χ p*w p
  calc
    _=∑ i∈P,χ i*w i := by
      apply Finset.sum_congr rfl
      intro i hi
      change w i=(if i∈P then 1 else 0)*w i
      rw [ite_eq_left hi,one_mul]
    _=∑ i∈originalRawEightOffTerminalTail,χ i*w i := by
      apply Finset.sum_subset tail
      intro i _ no
      change (if i∈P then 1 else 0)*w i=0
      rw [ite_eq_right no,zero_mul]
    _=_ := by
      change (∑ i∈({r,q,p}:Finset (Fin 18)),χ i*w i)=_
      rw [Finset.sum_insert (by decide : r∉({q,p}:Finset (Fin 18))),
        Finset.sum_pair (by decide : q≠p)]
      have on : χ r=1 := ite_eq_left rIn
      rw [on,one_mul,add_assoc]

/-- Convert zero r-block mass to the actual normalized r read,
with selected peer weight ratios and three explicit denominators. -/
theorem original_raw_eight_fourthlast_zero_block_row_relation {x : K}
    (tail : originalAllowedClockPool A b x⊆originalRawEightOffTerminalTail)
    (rIn : literalRawEightFourthLast18∈originalAllowedClockPool A b x)
    (r0 : b literalRawEightFourthLast18*reflectedClock A literalRawEightFourthLast18≠0)
    (q0 : b literalRawEightThirdLast18*reflectedClock A literalRawEightThirdLast18≠0)
    (p0 : b penultimate18*reflectedClock A penultimate18≠0)
    (w : Fin 18→K) (quiet : originalAllowedBlockMass A b x w=0) :
    rawEightNormalizedTailRow A b w literalRawEightFourthLast18=
      -(rawEightFourthLastRatio A b x literalRawEightThirdLast18*
        rawEightNormalizedTailRow A b w literalRawEightThirdLast18)-
      rawEightFourthLastRatio A b x penultimate18*rawEightNormalizedTailRow A b w penultimate18 := by
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let wR := rawEightNormalizedTailRow A b w r
  let wQ := rawEightNormalizedTailRow A b w q
  let wP := rawEightNormalizedTailRow A b w p
  let dQ := rawEightFourthLastRatio A b x q
  let dP := rawEightFourthLastRatio A b x p
  have mass : wR+dQ*wQ+dP*wP=0 := by
    calc
      _=originalAllowedBlockMass A b x w/(b r*reflectedClock A r) := by
        rw [original_raw_eight_fourthlast_block_sum tail rIn w]
        dsimp only [wR,wQ,wP,dQ,dP,rawEightNormalizedTailRow,rawEightFourthLastRatio]
        rw [original_raw_eight_paid_ratio_factor _ _ _ _ q0,
          original_raw_eight_paid_ratio_factor _ _ _ _ p0]
        simp only [add_div]
        rfl
      _=0 := by rw [quiet,zero_div]
  change wR=-(dQ*wQ)-dP*wP
  calc
    _=(wR+dQ*wQ+dP*wP)-dQ*wQ-dP*wP := by ring
    _=_ := by rw [mass,zero_sub]

#print axioms raw_eight_fourthlast_ratio_selected_clock
#print axioms original_raw_eight_fourthlast_block_sum
#print axioms original_raw_eight_fourthlast_zero_block_row_relation

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
