module
public import ERK12WidthEighteenMinimumQZeroFirstContact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Without an exterior numeric-zero predecessor, the constant
head is separately paid. Its scalar input is origin-anchored by
the true D polynomial, not by a prescribed value of P at zero. -/
theorem actual_minimum_qzero_anchored_first_contact
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {i j : Fin 18} (C : FirstTwoCompletions (minimumEightPrefixRows M) (nodes A) i j)
    {S : Finset ℝ} {P : ℝ[X]}
    (profile : MinimumQZeroOpeningProfile (minimumEightPrefixRows M) (nodes A) w i S P)
    (noZero : ¬ ∃ k∈minimumEightPrefixRows M,k < i ∧ nodes A k=0) :
    (primitive (P+Polynomial.C (P.eval 0)*fixedLobattoFive ℝ)).eval (nodes A i)=0 := by
  let c := nodes A
  let f := P+Polynomial.C (P.eval 0)*fixedLobattoFive ℝ
  obtain ⟨iR,k,kR,ki,kc⟩ := mem_completion_rows.mp C.firstMem
  have ext := (minimum_eight_prefix_rows_actual M).2
  have ir := (ext i iR).1
  obtain ⟨_,indep⟩ :=
    actual_minimum_prefix_exterior_reads strict ho f6 last D F prot Head w4 quiet M marker gU rel
  have unequal := (indep k kR i iR (ne_of_lt ki) kc).2
  let after : Fin 18 := ⟨i.val+1,by omega⟩
  have ia : i < after := Nat.lt_succ_self _
  have fd : f.natDegree ≤ 5 :=
    natDegree_add_le_of_degree_le (profile.degree.trans (by decide))
      ((natDegree_C_mul_le _ _).trans fixed_lobatto_five_natDegree_le)
  have pd : (-(1:ℝ[X])).degree < (2:WithBot ℕ) := by simp [degree_neg]
  have input (l : Fin 18) (li : l < i) (lx : ¬live U l) :
      f.eval (c l)+(-(1:ℝ[X])).eval (c l)*w l=0 := by
    simp only [f,eval_add,eval_mul,eval_C,eval_neg,eval_one,fixed_lobatto_five_eval]
    by_cases lz : l=0
    · have zc := minimum_strict_origin_clock_zero strict
      have zw : w 0=0 := origin_zeroSpace strict 4 w4
      rw [lz,show c 0=0 from zc,zw]
      norm_num [originalLobattoClockD]
    · have lr : l.val < 12 := (show l.val < i.val from li).trans ir
      have lR := (minimum_eight_prefix_rows_iff last prot M l).mpr ⟨lr,lz,lx⟩
      have off : c l≠0 := fun eq=>noZero ⟨l,lR,li,eq⟩
      have root := (minimum_late_qzero_actual_exterior_prefix marker.originalLate gU rel lr lx).resolve_left off
      have wfit := (minimum_qzero_first_input_head_match strict last prot M marker gU rel C profile li lx).resolve_left off
      rw [show originalLobattoClockD (c l)=0 from root,show w l=P.eval (c l) from wfit]
      ring
  obtain ⟨Q,_,trace⟩ := actual_minimum_literal_exterior_primitive_payment strict prot Head M
    (inputStop:=i) (outputStop:=after) ir.le (by exact le_rfl) f (-1) fd pd input
  have left := trace k (ki.trans ia) (ext k kR).2.2
  have right := trace i ia (ext i iR).2.2
  rw [kc] at left
  exact (independent_completion_pair_zero unequal left right).1

#print axioms actual_minimum_qzero_anchored_first_contact

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
