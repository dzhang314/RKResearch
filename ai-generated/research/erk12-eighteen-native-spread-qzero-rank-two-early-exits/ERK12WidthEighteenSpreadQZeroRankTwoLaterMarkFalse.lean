module
public import ERK12WidthEighteenQZeroRankTwoLaterMarkFalse
public import ERK12WidthEighteenQZeroBetweenMark
public import ERK12WidthEighteenSpreadQZeroBeforeFifthFactoredPayment
public import ERK12NativeOneFreeConstantShiftExit
public import ERK12NativeOneFreeLinearShiftExit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A first/second early mark in the actual four-open plateau
forces a paid one-free P1/P0 shift, respectively. Both exact
scalar exits allow the new clock to be numerically zero. -/
theorem actual_spread_qzero_rank_two_mark_between_fourth_fifth_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18} {M : Finset K} {w : Fin 18→K}
    {T : SharpQZeroFiveOpenings A b w cut M 2} {F : SharpQZeroFourthOpening T}
    (E : SharpQZeroBetweenMark F)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (2+1))
    {g : Fin 18 → K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (five : M.card=5) (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0)
    (cap : (sharpNonmodelMarked A b w M T.last).card ≤ 2) : False := by
  let γ := nodes A T.last
  let a := nodes A E.i
  let B := sharpNonmodelMarked A b w M E.i
  let Z (x : K) : K := if x=γ then 0 else (finiteClockFactors B).eval x/T.slope x
  have z0 : Z γ=0 := ite_eq_left rfl
  have zlive (x : K) (xm : x ∈ M) (xγ : x ≠γ) : Z x ≠ 0 := by
    rw [show Z x=(finiteClockFactors B).eval x/T.slope x from ite_eq_right xγ]
    apply div_ne_zero _ (T.nz x xm)
    exact finite_clock_factors_eval_nonzero B (fun off=>(mem_sharpNonmodelMarked.mp off).1 xm)
  have iO : E.i ≤ E.o := by change E.i.val ≤ E.o.val; rw [E.step]; exact Nat.le_succ _
  have prior : T.last ≤ T.base := by change T.last.val ≤ T.base.val; rw [T.step]; exact Nat.le_succ _
  have oe := E.hi.trans prior
  have ie := iO.trans oe
  have before : B.card+1 ≤ 2 := E.oldCard.le.trans cap
  have newCard : (sharpNonmodelMarked A b w M E.o).card=B.card+1 := by
    rw [E.marks,Finset.card_insert_of_notMem E.fresh]
  have forward (s : ℕ) (sEq : B.card+s+1=2) :
      ∀ f P : K[X],f.natDegree ≤ 5 → f.eval 0=0 → P.natDegree ≤ s →
        (∀ x ∈ M,x ≠γ → f.eval x=Z x*P.eval x) →
        ∃ Q : K[X],Q.natDegree ≤ s ∧
          ∀ x ∈ M,x ≠γ → (primitive f).eval x=(x-a)*Z x*Q.eval x := by
    intro f P fd f0 pd read
    have pay := actual_spread_qzero_paid_factored_rooms strict ho f6 T ie oe E.step.le late line
      pure head core Qzero model (s:=s) (t:=s) (by change B.card+s < 2; omega)
      (by rw [newCard]; omega)
    obtain ⟨Q,Qd,qr⟩ := pay f P fd f0 pd (fun x hx=>by
      rw [E.oldModel] at hx
      have off : x ≠ γ := Finset.ne_of_mem_erase hx
      have inp := read x (Finset.mem_of_mem_erase hx) off
      rw [show Z x=(finiteClockFactors B).eval x/T.slope x from ite_eq_right off] at inp
      exact inp)
    refine ⟨Q,Qd,fun x xm xγ=>?_⟩
    have paid := qr x (show x ∈ sharpModelOpened A b M E.o by
      rw [E.newModel]; exact Finset.mem_erase.mpr ⟨xγ,xm⟩)
    change (primitive f).eval x=(finiteClockFactors (sharpNonmodelMarked A b w M E.o)).eval x/T.slope x*Q.eval x at paid
    rw [E.marks,finite_clock_factors_insert B E.fresh,eval_mul,eval_sub,eval_X,eval_C] at paid
    rw [show Z x=(finiteClockFactors B).eval x/T.slope x from ite_eq_right xγ]
    linear_combination paid
  by_cases h : B.card=0
  · exact fixed_one_free_linear_forward_shift_false M five (fun x xm=>(model x).mp xm)
      T.lastMem Z z0 zlive (forward 1 (by omega))
  · have x0 (x : K) (xm : x ∈ M) : x ≠ 0 := by
      intro e
      have rt := (model x).mp xm
      rw [e] at rt
      norm_num [originalLobattoClockD] at rt
    exact fixed_one_free_constant_forward_shift_false M five (fun x xm=>(model x).mp xm)
      x0 T.lastMem Z zlive (forward 0 (by omega))

#print axioms actual_spread_qzero_rank_two_mark_between_fourth_fifth_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
