module
public import ERK12WidthEighteenOriginalThirdLivingLateBudget
public import ERK12WidthEighteenMinimumProtectedAligned
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse WeightedNative RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual final four living outputs in the literal equality
slice pay a genuine nonzero penultimate quadratic reverse seed.
Strictness permits no donor to the penultimate reflected column
except the terminal, whose reflected weight is zero. This identity
does not assume prior reverse alignment. -/
theorem actual_minimum_literal_raw_eight_penultimate_seed
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (axis : coordinate (K:=K) t∈treeSpace A 6) (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    t=Fin.last 17 ∧ reflectedClock A (Fin.last 17)=0 ∧
    b penultimate18≠0 ∧ reflectedClock A penultimate18≠0 ∧
    quadraticSeed A b penultimate18=-(b penultimate18*(reflectedClock A penultimate18)^2) ∧
    quadraticSeed A b penultimate18≠0 := by
  have tLast := actual_width_eighteen_last_active_eq_last strict ho last
  obtain ⟨_,_,_,_,late⟩ :=
    actual_minimum_literal_entirely_raw_eight_timing_band strict ho f6 last axis raw eight
  have pLive := late penultimate18 (by decide)
  obtain ⟨unit,_,other⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have pn : penultimate18≠t := fun eq=>(by decide : penultimate18≠Fin.last 17) (eq.trans tLast)
  have pOff := (other penultimate18 pn pLive).1
  have yt : reflectedClock A (Fin.last 17)=0 := by
    change (1:K)-nodes A (Fin.last 17)=0
    rw [←tLast,unit,sub_self]
  have yp : reflectedClock A penultimate18≠0 := sub_ne_zero.mpr pOff.symm
  have penH : quadraticSeed A b penultimate18=-(b penultimate18*(reflectedClock A penultimate18)^2) := by
    rw [quadratic_seed_literal]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mat_transpose_penultimate strict,diag_apply,
      yt,zero_mul,mul_zero,zero_sub]
    ring
  refine ⟨tLast,yt,pLive,yp,penH,?_⟩
  rw [penH,neg_ne_zero]
  exact mul_ne_zero pLive (pow_ne_zero _ yp)

/-- The penultimate protected record in the literal equality chart.
Alignment is explicit here, and the h-label count is not assumed. -/
theorem actual_minimum_literal_raw_eight_protected_of_alignment
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (axis : coordinate (K:=K) t∈treeSpace A 6) (raw : zeroSpace A 6≤ghostSpace b)
    (eight : ((physicalZeroSites b).erase 0).card=8) (first : firstSeed A b=0) :
    MinimumProtectedAligned A b t := by
  obtain ⟨tLast,yt,pLive,yp,penH,penHLive⟩ :=
    actual_minimum_literal_raw_eight_penultimate_seed strict ho f6 last axis raw eight
  have aligned := mat_transpose_b_eq_reflected first
  have pen : mat A.transpose b penultimate18≠0 := by
    rw [aligned,diag_apply]
    exact mul_ne_zero yp pLive
  have terminalH : quadraticSeed A b (Fin.last 17)=0 := by
    rw [←tLast]
    exact mem_tailZero.mp (last.seed_tail strict first 1) t le_rfl
  exact ⟨tLast,aligned,tLast ▸ last.live,yt,pen,pLive,yp,penH,penHLive,terminalH⟩

#print axioms actual_minimum_literal_raw_eight_penultimate_seed
#print axioms actual_minimum_literal_raw_eight_protected_of_alignment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
