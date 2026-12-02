module

public import ERK12WidthEighteenCyclicRankTwoSmallJacobiExits
public import RKActiveCubicScalarExit

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Both quotients exclude an active original origin at real cyclic head length two -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical

noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

theorem CyclicActualHeadFrame.real_rank_two_active_origin_false
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    (noEigen : ∀ a : ℝ, diag (reflectedClock A) (firstSeed A b) ≠ a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A)) ≤ back A b 1)
    {U : Submodule ℝ (Fin 18 → ℝ)} {w : Fin 18 → ℝ}
    (M : CyclicActualHeadFrame A b 2 U w) (active0 : firstSeed A b 0 ≠ 0) : False := by
  obtain ⟨R,H,T⟩ := M.rank_two_paid_quartic strict ho f6 nonaligned noEigen escape
  obtain ⟨x,P,xn,pn,degree,_,three,root,p1,p2,moments⟩ :=
    M.rank_two_active_origin_scalar_ports strict ho f6 nonaligned noEigen escape active0 T
  let D := originalCyclicDormantClocks A b
  rcases degree with two | cubic
  · exact real_rank_two_active_quadratic_quotient_false two pn D three root p1 moments
  · have dd : (nodalHull D).natDegree = 3 := (natDegree_nodalHull D).trans three
    have dr : P.eval x = 0 ∨ (nodalHull D).eval x = 0 := root.imp id nodalHull_eval_of_mem
    have marks (k : Fin 2) : (primitive (X ^ (1 + k.val) * P)).eval x = 0 := by
      fin_cases k
      · simpa using p1
      · exact p2
    exact ActiveCubic.active_cubic_quotient_false cubic pn dd xn dr marks moments

#print axioms CyclicActualHeadFrame.real_rank_two_active_origin_false

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
