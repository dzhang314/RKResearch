module
public import ERK12WidthEighteenQZeroR3NoOpeningMark
public import ERK12WidthEighteenQZeroR3PostOpeningBudget
public import ERK12WidthEighteenSpreadQZeroPaidMarkStep
public import ERK12NativeAnchoredScalarSurjection
public import ERK12NativeRealFullSmallFlagSwitch

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- The actual rank-three zero-numerator chart cannot enter
the full opened grid with no early head-only marks. Here the
witnessed base is the fifth opening in the original chronology.
The next two original physical events are paid separately. -/
theorem actual_real_spread_qzero_rank_three_no_opening_mark_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18}
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ ℝ∙η)
    {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18 → ℝ} {α : ℝ} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset ℝ} (five : M.card=5)
    (model : ∀ x : ℝ,x ∈ M ↔ originalLobattoClockD x=0)
    (T : SharpRankThreePostOpenFrame A b w cut M)
    (empty : sharpFixedOpeningEvents A b w M T.slope T.base=∅) : False := by
  let E := sharpFixedOpeningEvents A b w M T.slope
  let Z (x : ℝ) := (T.slope x)⁻¹
  have x0 (x : ℝ) (hx : x ∈ M) : x ≠ 0 :=
    ne_of_gt (real_fixed_lobatto_node_in_unit ((model x).mp hx)).1
  have z0 (x : ℝ) (hx : x ∈ M) : Z x ≠ 0 := inv_ne_zero (T.nonzero x hx)
  obtain ⟨i,j,u,v,bi,ju,vc,ij,uv,ei,offi,ej,eu,offu,ev⟩ :=
    sharp_rank_three_postopen_two_actual_events T
  let a := nodes A i
  let d := nodes A u
  have firstLE : i ≤ j := by change i.val ≤ j.val; rw [ij]; exact Nat.le_succ _
  have nextLE : u ≤ v := by change u.val ≤ v.val; rw [uv]; exact Nat.le_succ _
  have e0 : E i=∅ := ei.trans empty
  have e1 : E j=({a}:Finset ℝ) := by
    change E j=insert a (E i) at ej
    rw [ej,e0,Finset.insert_empty]
  have e2 : E u=({a}:Finset ℝ) := eu.trans e1
  have e3 : E v=insert d ({a}:Finset ℝ) := by
    change E v=insert d (E u) at ev
    rwa [e2] at ev
  have diff : d ≠ a := by
    intro he
    apply offu
    change d ∈ E u
    rw [e2,he]
    exact Finset.mem_singleton_self _
  have atI : SharpClockMarkState A b w i M ∅ T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix bi T.tied
    change SharpClockMarkState A b w i M (E i) T.slope at st
    rwa [e0] at st
  have atJ : SharpClockMarkState A b w j M (insert a ∅) T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix (bi.trans firstLE) T.tied
    change SharpClockMarkState A b w j M (E j) T.slope at st
    rw [e1] at st
    simpa only [Finset.insert_empty] using st
  have atU : SharpClockMarkState A b w u M ({a}:Finset ℝ) T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix (bi.trans (firstLE.trans ju)) T.tied
    change SharpClockMarkState A b w u M (E u) T.slope at st
    rwa [e2] at st
  have atV : SharpClockMarkState A b w v M (insert d ({a}:Finset ℝ)) T.slope := by
    have st := sharp_fixed_opening_state_at_later_prefix
      (bi.trans (firstLE.trans (ju.trans nextLE))) T.tied
    change SharpClockMarkState A b w v M (E v) T.slope at st
    rwa [e3] at st
  have ic := firstLE.trans (ju.trans (nextLE.trans vc))
  have jc := ju.trans (nextLE.trans vc)
  have uc := nextLE.trans vc
  have pay1 := actual_spread_qzero_paid_mark_step strict ho f6 ic jc ij.le late line pure head
    core Qzero five model x0 T.nonzero (by simp : a ∉ (∅:Finset ℝ))
    (s:=2) (by decide) atI atJ
  have read1 : ∀ P : ℝ[X],P.natDegree ≤ 2 → ∃ Q : ℝ[X],Q.natDegree ≤ 2 ∧
      ∀ x ∈ M,(primitive (anchoredGridInput M Z P)).eval x=(x-a)*Z x*Q.eval x := by
    simpa only [Z,finiteClockFactors,Finset.prod_empty,eval_one,one_div] using pay1
  obtain ⟨F⟩ := anchored_grid_forward_gives_derivative_family M five x0 Z a 2 M
    (fun _ hx=>hx) (by rw [five]; decide) z0 read1
  obtain ⟨x,y,xm,ym,_,_,_,_,xp,yn⟩ := real_fixed_lobatto_adjacent_derivative_signs M five model
  have fclass := real_fixed_full_support_small_flag_pair five (fun x h=>(model x).mp h)
    (by decide : 1 ≤ 2 ∧ 2 ≤ 2) z0 F xm ym xp yn
  have aEnd : a=0 ∨ a=1 := fclass.imp And.left And.left
  let V (x : ℝ) := (x-a)*Z x
  have V0 (x : ℝ) (xm : x ∈ M) : V x ≠ 0 := by
    have h := real_fixed_lobatto_node_in_unit ((model x).mp xm)
    have away : x ≠ a := by
      rcases aEnd with e|e
      · rw [e]; exact ne_of_gt h.1
      · rw [e]; exact ne_of_lt h.2
    exact mul_ne_zero (sub_ne_zero.mpr away) (z0 x xm)
  have pay2 := actual_spread_qzero_paid_mark_step strict ho f6 uc vc uv.le late line pure head
    core Qzero five model x0 T.nonzero (by simpa only [Finset.mem_singleton] using diff)
    (s:=1) (by rw [Finset.card_singleton]) atU atV
  have read2 : ∀ P : ℝ[X],P.natDegree ≤ 1 → ∃ Q : ℝ[X],Q.natDegree ≤ 1 ∧
      ∀ x ∈ M,(primitive (anchoredGridInput M V P)).eval x=(x-d)*V x*Q.eval x := by
    simpa only [V,Z,finiteClockFactors,Finset.prod_singleton,eval_sub,eval_X,eval_C,div_eq_mul_inv] using pay2
  obtain ⟨G⟩ := anchored_grid_forward_gives_derivative_family M five x0 V d 1 M
    (fun _ hx=>hx) (by rw [five]; decide) V0 read2
  exact real_fixed_full_small_flag_switch_false five model diff z0 F G

#print axioms actual_real_spread_qzero_rank_three_no_opening_mark_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
