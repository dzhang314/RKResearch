module
public import ERK12WidthEighteenQZeroBeforeFifthFactoredPayment
public import ERK12WidthEighteenSpreadQZeroBeforeFifthPayment
public import ERKNativeFiniteClockFactors
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The scalar-room weights are the paid product of all actual
foreign head clocks divided by the literal first opening slope.
One-row payment followed by exact finite-grid factor division
has no degree-drop or leading-coefficient guard. -/
theorem actual_spread_qzero_paid_factored_rooms
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut i o : Fin 18} {M : Finset K} {r : ℕ} {w : Fin 18→K}
    (T : SharpQZeroFiveOpenings A b w cut M r)
    (ie : i ≤ T.base) (oe : o ≤ T.base)
    (step : o.val ≤ i.val+1)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0)
    {s t : ℕ}
    (debit : (sharpNonmodelMarked A b w M i).card+s < r)
    (room : r ≤ (sharpNonmodelMarked A b w M o).card+t) :
    let Z (n : Fin 18) (x : K) := (finiteClockFactors (sharpNonmodelMarked A b w M n)).eval x/T.slope x
    ∀ f P : K[X],f.natDegree ≤ 5 → f.eval 0=0 → P.natDegree ≤ s →
      (∀ x ∈ sharpModelOpened A b M i,f.eval x=Z i x*P.eval x) →
      ∃ Q : K[X],Q.natDegree ≤ t ∧ ∀ x ∈ sharpModelOpened A b M o,(primitive f).eval x=Z o x*Q.eval x := by
  dsimp only
  intro f P fd f0 Pd firstRead
  let B := sharpNonmodelMarked A b w M i
  let U := sharpNonmodelMarked A b w M o
  let p := finiteClockFactors B*P
  have pd : p.natDegree < r := by
    have h := natDegree_mul_le (p:=finiteClockFactors B) (q:=P)
    rw [finite_clock_factors_degree] at h
    change p.natDegree ≤ B.card+P.natDegree at h
    change B.card+s < r at debit
    omega
  have rd (x : K) (pressed : x ∈ sharpModelOpened A b M i) : f.eval x*T.slope x=p.eval x := by
    have xm := (mem_sharpModelOpened.mp pressed).1
    rw [firstRead x pressed]
    change ((finiteClockFactors B).eval x/T.slope x)*P.eval x*T.slope x=
      (finiteClockFactors B*P).eval x
    rw [eval_mul,mul_right_comm,div_mul_cancel₀ _ (T.nz x xm)]
  have mk (x : K) (xb : x ∈ sharpNonmodelMarked A b w M i) : p.eval x=0 := by
    change (finiteClockFactors B*P).eval x=0
    rw [eval_mul,finite_clock_factors_eval_zero B xb,zero_mul]
  obtain ⟨q,qd,qRead,marked⟩ := actual_spread_qzero_paid_before_fifth strict ho f6 T
    ie oe step late line pure head core Qzero model f p fd f0 pd rd mk
  obtain ⟨Q,Qd,rep⟩ := finite_clock_factors_divide_paid_polynomial U q (s:=t) (qd.trans room) marked
  refine ⟨Q,Qd,fun x xo=>?_⟩
  have xm := (mem_sharpModelOpened.mp xo).1
  have r := (eq_div_iff (T.nz x xm)).mpr (qRead x xo)
  change (primitive f).eval x=(finiteClockFactors U).eval x/T.slope x*Q.eval x
  rw [r,rep,eval_mul]
  ring

#print axioms actual_spread_qzero_paid_factored_rooms
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
