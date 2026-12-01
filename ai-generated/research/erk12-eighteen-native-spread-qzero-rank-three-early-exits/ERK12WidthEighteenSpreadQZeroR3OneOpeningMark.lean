module
public import ERK12WidthEighteenQZeroR3OneOpeningMark
public import ERK12WidthEighteenSpreadQZeroR3FifthOpeningPayment
public import ERK12NativeAnchoredOneFreeSurjection
public import ERK12NativeAnchoredScalarSurjection
public import ERK12NativeFixedOneFreeOpeningExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The actual original width-18 rank-three Q=0 chart cannot
have exactly one head-only mark at its literal fifth model
opening. The preceding one-free opening and one subsequent
actual event are paid on their own original stage indices.
Valid in characteristic zero when the full model grid exists. -/
theorem actual_spread_qzero_rank_three_one_opening_mark_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18}
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18 → K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (five : M.card=5)
    (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (T : SharpRankThreeLiteralFifth A b w cut M)
    (one : (sharpFifthOpeningMarkSet T).card=1) : False := by
  let B := sharpFifthOpeningMarkSet T
  let Z := sharpFifthOpeningWeight T
  let E := sharpFixedOpeningEvents A b w M T.frame.slope
  let γ := nodes A T.frame.lastOpening
  have x0 (x : K) (xm : x ∈ M) : x ≠ 0 := original_fixed_root_nonzero ((model x).mp xm)
  have z0 (x : K) (xm : x ∈ M) : Z x ≠ 0 := sharp_fifth_opening_weight_ne_zero T xm
  obtain ⟨i,j,u,v,bi,ju,vc,ij,uv,ei,off,ej,eu,off2,ev⟩ :=
    sharp_rank_three_postopen_two_actual_events T.frame
  let a := nodes A i
  have same : E T.frame.base=B := sharp_fifth_opening_has_exact_head_only_events T
  have eI : E i=B := ei.trans same
  have eJ : E j=insert a B := by
    change E j=insert a (E i) at ej
    rwa [eI] at ej
  have distinct : a ∉ B := by
    intro inB
    apply off
    change a ∈ E i
    rwa [eI]
  have ijLe : i ≤ j := by change i.val ≤ j.val; rw [ij]; exact Nat.le_succ _
  have uvLe : u ≤ v := by change u.val ≤ v.val; rw [uv]; exact Nat.le_succ _
  have jc := ju.trans (uvLe.trans vc)
  have ic := ijLe.trans jc
  have stI : SharpClockMarkState A b w i M B T.frame.slope := by
    have s := sharp_fixed_opening_state_at_later_prefix bi T.frame.tied
    change SharpClockMarkState A b w i M (E i) T.frame.slope at s
    rwa [eI] at s
  have stJ : SharpClockMarkState A b w j M (insert a B) T.frame.slope := by
    have s := sharp_fixed_opening_state_at_later_prefix (bi.trans ijLe) T.frame.tied
    change SharpClockMarkState A b w j M (E j) T.frame.slope at s
    rwa [eJ] at s
  have deg : B.card+1+1=3 := by rw [show B.card=1 from one]
  have paid := actual_spread_qzero_paid_mark_step strict ho f6 ic jc ij.le late line pure head
    core Qzero five model x0 T.frame.nonzero distinct deg stI stJ
  have forward : ∀ P : K[X],P.natDegree ≤ 1 → ∃ Q : K[X],Q.natDegree ≤ 1 ∧
      ∀ x ∈ M,(primitive (anchoredGridInput M Z P)).eval x=(x-a)*Z x*Q.eval x := paid
  obtain ⟨F⟩ := anchored_grid_forward_gives_derivative_family M five x0 Z a 1 M
    (fun _ hx=>hx) (by rw [five]; decide) z0 forward
  have first := actual_spread_qzero_rank_three_one_mark_fifth_opening_payment strict ho f6 late
    line pure head core Qzero model T one
  obtain ⟨f,P,fd,f0,Pd,value,reads⟩ :=
    anchored_one_free_opening_pays_weight_preimage M five x0 T.clockMem Z z0 first
  exact fixed_one_free_opening_followed_by_small_flag_false M five (fun x xm=>(model x).mp xm)
    T.clockMem z0 F fd f0 Pd value reads

#print axioms actual_spread_qzero_rank_three_one_opening_mark_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
