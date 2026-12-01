module
public import ERK12WidthEighteenQZeroR3LiteralFifth
public import ERK12WidthEighteenFreeModelKeepsTies
public import ERK12WidthEighteenQZeroPaidMarkStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def sharpFifthOpeningMarkSet {w : Fin 18 → K} {cut : Fin 18} {M : Finset K}
    (F : SharpRankThreeLiteralFifth A b w cut M) : Finset K :=
  sharpNonmodelMarked A b w M F.frame.base

def sharpFifthOpeningWeight {w : Fin 18 → K} {cut : Fin 18} {M : Finset K}
    (F : SharpRankThreeLiteralFifth A b w cut M) (x : K) : K :=
  (finiteClockFactors (sharpFifthOpeningMarkSet F)).eval x/F.frame.slope x

theorem sharp_fifth_opening_has_exact_head_only_events
    {w : Fin 18 → K} {cut : Fin 18} {M : Finset K}
    (F : SharpRankThreeLiteralFifth A b w cut M) :
    sharpFixedOpeningEvents A b w M F.frame.slope F.frame.base=sharpFifthOpeningMarkSet F := by
  ext x
  by_cases xm : x ∈ M
  · exact ⟨fun e=>((mem_sharp_fixed_opening_event_model xm).mp e (F.frame.tied x xm).1).elim,
      fun e=>((mem_sharpNonmodelMarked.mp e).1 xm).elim⟩
  · unfold sharpFifthOpeningMarkSet
    rw [mem_sharp_fixed_opening_event_foreign xm,mem_sharpNonmodelMarked]
    simp only [xm,not_false_eq_true,true_and]

theorem sharp_fifth_opening_weight_ne_zero
    {w : Fin 18 → K} {cut : Fin 18} {M : Finset K}
    (F : SharpRankThreeLiteralFifth A b w cut M) {x : K} (xm : x ∈ M) :
    sharpFifthOpeningWeight F x ≠ 0 :=
  div_ne_zero (finite_clock_factors_eval_nonzero _ (fun h=>(mem_sharpNonmodelMarked.mp h).1 xm))
    (F.frame.nonzero x xm)

/-- Literal one-mark fifth opening. Before the new row the
remaining model is completely free (both scalar and head can
be cleared); afterwards its genuine fixed tie is present.
Degree one input head becomes degree two output after the
same foreign factor, using precisely one original strict row. -/
theorem actual_qzero_rank_three_one_mark_fifth_opening_payment
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    {cut : Fin 18} {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18 → K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (F : SharpRankThreeLiteralFifth A b w cut M) (one : (sharpFifthOpeningMarkSet F).card=1)
    (f P : K[X]) (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0) (pd : P.natDegree ≤ 1)
    (fits : ∀ x ∈ M,x ≠ nodes A F.frame.lastOpening →
      f.eval x=sharpFifthOpeningWeight F x*P.eval x) :
    ∃ Q : K[X],Q.natDegree ≤ 2 ∧
      ∀ x ∈ M,(primitive f).eval x=sharpFifthOpeningWeight F x*Q.eval x := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let i := F.frame.lastOpening
  let o := F.frame.base
  let γ := c i
  let B := sharpFifthOpeningMarkSet F
  let p := finiteClockFactors B*P
  have io : i ≤ o := by change i.val ≤ o.val; rw [F.frame.step]; exact Nat.le_succ _
  have ic : i ≤ cut := io.trans F.frame.measured
  have now : ¬blockMatch c 1 U γ cut.val := by
    intro hidden
    have opened : γ ∈ sharpModelOpened A b M o := by rw [F.frame.modelOpenings]; exact F.clockMem
    exact (mem_sharpModelOpened.mp opened).2 (blockMatch_of_earlier_prefix F.frame.measured hidden)
  have γhead := actual_qzero_future_model_opening_keeps_its_head_free strict ho f6 allRaw ic late
    line head core Qzero ((model γ).mp F.clockMem) F.freeBefore now
  have pD : (-p).degree < (3:WithBot ℕ) := by
    rw [degree_neg]
    have h := natDegree_mul_le (p:=finiteClockFactors B) (q:=P)
    rw [finite_clock_factors_degree,show B.card=1 from one] at h
    change p.natDegree ≤ 1+P.natDegree at h
    have po : p.natDegree < 3 := by omega
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr po)
  have scalar (n : Fin 18) (nc : n ≤ cut) (I : K[X]) (I0 : I.eval 0=0)
      (x : K) (xm : x ∉ M) :
      blockMatch c (I.eval x • (1:Fin 18→K)) U x n.val := by
    by_cases z : x=0
    · rw [z,I0,zero_smul]
      exact blockMatch_zero_read
    exact blockMatch_smul_read _ (actual_qzero_nonmodel_constant_matches core (late.mono nc) Qzero z
      (fun h=>xm ((model x).mpr h)))
  have old : ∀ x,blockMatch c (evalNodes A f+weightedEval c w (-p)) U x i.val := by
    intro x
    apply (blockMatch_read_congr (w:=f.eval x • (1:Fin 18→K)+(-p.eval x) • w) (by
      intro j _ label
      simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply]
      change f.eval (c j)+(-p).eval (c j)*w j=
        (f.eval x • (1:Fin 18→K)) j+((-p.eval x) • w) j
      simp only [label,eval_neg,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one])).mpr
    by_cases xm : x ∈ M
    · by_cases xγ : x=γ
      · rw [xγ]
        exact blockMatch_add_read (blockMatch_smul_read _ F.freeBefore) (blockMatch_smul_read _ γhead)
      · have tie := blockMatch_of_earlier_prefix io (F.frame.tied x xm).1
        have vis : ¬blockMatch c w U x i.val := by
          intro h
          have combined := blockMatch_add_read tie (blockMatch_smul_read (F.frame.slope x) h)
          rw [sub_add_cancel] at combined
          exact F.seenOthers x xm xγ combined
        apply (blockMatch_two_feature_read_with_tie tie vis _ _).mpr
        rw [fits x xm xγ,show p.eval x=(finiteClockFactors B).eval x*P.eval x from eval_mul]
        dsimp only [sharpFifthOpeningWeight]
        field_simp [F.frame.nonzero x xm] <;> ring
    · have clear := scalar i ic f f0 x xm
      by_cases active : x ∈ B
      · have key : p.eval x=0 := by
          change (finiteClockFactors B*P).eval x=0
          rw [eval_mul,finite_clock_factors_eval_zero B active,zero_mul]
        rw [key,neg_zero,zero_smul,add_zero]
        exact clear
      · have wfree : blockMatch c w U x i.val := not_not.mp (fun h=>active (by
          change x ∈ sharpNonmodelMarked A b w M o
          rw [F.sameForeign]
          exact mem_sharpNonmodelMarked.mpr ⟨xm,h⟩))
        exact blockMatch_add_read clear (blockMatch_smul_read _ wfree)
  obtain ⟨v,vU,Q,Qd,trace⟩ := actual_all_raw_mixed_prefix_mask_payment strict ho f6 allRaw
    F.frame.step.le (late.mono F.frame.measured) line pure head f (-p) fd pD old
  let J := primitive f
  have J0 : J.eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have q3 : Q.natDegree ≤ 3 := by
    by_cases zq : Q=0
    · simp [zq]
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt zq).mpr Qd)
  have killed (x : K) (xb : x ∈ B) : Q.eval x=0 := by
    have seen := mem_sharpNonmodelMarked.mp xb
    have clear := scalar o F.frame.measured J J0 x seen.1
    have combo := all_raw_paid_global_trace_late_block_read vU trace x
    by_contra noz
    have h := blockMatch_sub_read clear combo
    have e : (J.eval x • (1:Fin 18→K))-(J.eval x • (1:Fin 18→K)+(-Q.eval x) • w)=Q.eval x • w := by
      funext j
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
      ring
    rw [e] at h
    exact seen.2 ((blockMatch_nonzero_smul_read noz).mp h)
  obtain ⟨out,od,fac⟩ := finite_clock_factors_divide_paid_polynomial B Q (s:=2)
    (by rw [show B.card=1 from one]; exact q3) killed
  refine ⟨out,od,fun x xm=>?_⟩
  have combo := all_raw_paid_global_trace_late_block_read vU trace x
  obtain ⟨tie,vis⟩ := F.frame.tied x xm
  have rel := (blockMatch_two_feature_read_with_tie tie vis _ _).mp combo
  have pay := sub_eq_zero.mp (show J.eval x*F.frame.slope x-Q.eval x=0 by
    simpa only [sub_eq_add_neg] using rel)
  have eq := (eq_div_iff (F.frame.nonzero x xm)).mpr pay
  change J.eval x=(finiteClockFactors B).eval x/F.frame.slope x*out.eval x
  rw [eq,fac,eval_mul]
  ring

#print axioms sharp_fifth_opening_has_exact_head_only_events
#print axioms actual_qzero_rank_three_one_mark_fifth_opening_payment
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
