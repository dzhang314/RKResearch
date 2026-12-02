module

public import ERK12WidthEighteenCyclicRankTwoFirstZero
public import ERK12WidthEighteenLegendreQuarticFactorExit
public import ERK12WidthEighteenLegendreSixModel

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # No quiet raw original origin in the real length-two cyclic chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- In both original masks, an order-twelve strictly explicit
minimum-sextic cyclic tableau with a length-two head cannot have
zero ordinary weight and zero first residual at its true origin.
The original first off-core head zero need not itself be dormant. -/
theorem CyclicActualHeadFrame.real_rank_two_quiet_raw_origin_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b 2 U w) (raw : b 0=0) (quiet : firstSeed A b 0=0) : False := by
  obtain ⟨R,H,T⟩ := M.rank_two_paid_quartic strict ho f6 nonaligned noEigen escape
  obtain ⟨j,J⟩ := M.rank_two_first_head_zero strict ho f6 nonaligned noEigen escape T
  let L := minimumLegendreSix ℝ
  let e := coordinate (K:=ℝ) (0:Fin 18)
  have eRaw : e∈ghostSpace b := axis_in_ghostSpace raw
  have e6 : e∈treeSpace A 6 := actual_minimum_cyclic_seed_null_axis strict ho f6
    nonaligned noEigen escape quiet
  have original : e-evalNodes A L∈zeroSpace A 6 := actual_raw_origin_legendre_six_model strict ho
    eRaw e6 (by simp [e,coordinate])
  have readJ := M.rank_two_off_core_head_zero_sixth J.offCore J.zeroHead original
  have rootJ : L.eval (nodes A j)=0 := by
    have e0 : e j=0 := by simp [e,coordinate,J.nonorigin]
    simpa only [Pi.sub_apply,evalNodes_apply,e0,zero_sub,neg_eq_zero] using readJ
  have model := original
  rw [M.head.six] at model
  obtain ⟨u,hu,Q,qdeg,decomp⟩ := HeadFiber.exists_poly model
  have q2 : Q.natDegree≤2 := by
    by_cases q0 : Q=0
    · simp [q0]
    · have qd : Q.natDegree<3 := (natDegree_lt_iff_degree_lt q0).mpr qdeg
      exact Nat.le_of_lt_succ qd
  have qn2 : (-Q).natDegree≤2 := by rw [natDegree_neg]; exact q2
  have degree : (R*(-Q)).natDegree≤6 := natDegree_mul_le_of_le T.degree qn2
  let S := weightedSites (nodes A) (firstSeed A b)
  have card : 12≤S.card := M.rank_two_active_offsets_ge_twelve strict ho f6
    nonaligned noEigen escape
  have small (P : ℝ[X]) (d : P.natDegree≤6) : P.degree < (S.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show P.natDegree<S.card by omega))
  have factor : L=R*(-Q) := by
    apply eq_of_degrees_lt_of_eval_finset_eq S (small L minimum_legendre_six_nat_degree_le)
      (small _ degree)
    intro x hx
    obtain ⟨i,gi,rel⟩ := mem_weightedSites.mp hx
    have i0 : i≠0 := fun r=>gi (r.symm ▸ quiet)
    have ei : e i=0 := by simp [e,coordinate,i0]
    have ui := M.core_read_zero
      (fun h=>gi ((cyclic_internal_null_weights_zero i).mp h).2.2) hu
    have r := congrFun decomp i
    simp only [Pi.sub_apply,Pi.add_apply,evalNodes_apply,weightedEval_apply,ei,ui,
      zero_sub,zero_add,T.trace i gi,rel] at r
    rw [eval_mul,eval_neg]
    linear_combination -r
  exact real_legendre_six_quartic_factor_primitive T.degree qn2 factor rootJ J.forward

#print axioms CyclicActualHeadFrame.real_rank_two_quiet_raw_origin_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
