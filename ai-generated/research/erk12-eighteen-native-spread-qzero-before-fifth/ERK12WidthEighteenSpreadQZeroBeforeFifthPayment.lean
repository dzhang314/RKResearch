module
public import ERK12WidthEighteenSpreadMixedPrefixPayment
public import ERK12WidthEighteenQZeroBeforeFifthPayment
public import ERK12WidthEighteenSpreadQZeroLiteralFiveOpenings
public import ERK12WidthEighteenSpreadQZeroPaidMarkStep
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A one-row advance at or before the fifth opening transports the
literal scalar room on already-open models, while the free models
are arbitrary. Previously/just visible foreign head reads are
accounted for separately, including numeric zero. -/
theorem actual_spread_qzero_paid_before_fifth
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut inputStop outputStop : Fin 18} {M : Finset K} {r : ℕ} {w : Fin 18→K}
    (T : SharpQZeroFiveOpenings A b w cut M r)
    (ie : inputStop ≤ T.base) (oe : outputStop ≤ T.base)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0)
    (f p : K[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0) (pd : p.natDegree < r)
    (read : ∀ x∈sharpModelOpened A b M inputStop,f.eval x*T.slope x=p.eval x)
    (marks : ∀ x∈sharpNonmodelMarked A b w M inputStop,p.eval x=0) :
    ∃ P : K[X],P.natDegree≤r ∧
      (∀ x∈sharpModelOpened A b M outputStop,(primitive f).eval x*T.slope x=P.eval x) ∧
      ∀ x∈sharpNonmodelMarked A b w M outputStop,P.eval x=0 := by
  let G := sharpRawAnchoredBalanced A b
  let c := nodes A
  have scalar (n : Fin 18) (nb : n ≤ T.base) (h : K[X]) (h0 : h.eval 0=0)
      (x : K) (xm : x ∉ M) :
      blockMatch c (h.eval x • (1:Fin 18→K)) G x n.val := by
    by_cases z0 : x=0
    · rw [z0,h0,zero_smul]
      exact blockMatch_zero_read
    · have clear := actual_qzero_nonmodel_constant_matches core (late.mono (nb.trans T.measured)) Qzero z0
        (fun a=>xm ((model _).mpr a))
      exact blockMatch_smul_read _ clear
  have tied (n : Fin 18) (nb : n ≤ T.base) (x : K) (xm : x∈M) :
      blockMatch c (1-T.slope x • w) G x n.val :=
    blockMatch_of_earlier_prefix nb (T.tied x xm).1
  have modelRead (n : Fin 18) (nb : n ≤ T.base) (x : K) (xm : x∈M)
      (opened : x∈sharpModelOpened A b M n) : ¬blockMatch c w G x n.val := by
    intro hide
    apply (mem_sharpModelOpened.mp opened).2
    have clear := blockMatch_add_read (tied n nb x xm) (blockMatch_smul_read (T.slope x) hide)
    rwa [sub_add_cancel] at clear
  have bothHidden (x : K) (xm : x∈M) (free : x∉sharpModelOpened A b M inputStop) :
      blockMatch c 1 G x inputStop.val ∧ blockMatch c w G x inputStop.val := by
    have h1 : blockMatch c 1 G x inputStop.val :=
      not_not.mp (fun h=>free (mem_sharpModelOpened.mpr ⟨xm,h⟩))
    refine ⟨h1,?_⟩
    have h := blockMatch_sub_read h1 (tied inputStop ie x xm)
    rw [sub_sub_cancel] at h
    exact (blockMatch_nonzero_smul_read (T.nz x xm)).mp h
  have paid : ∀ x : K,blockMatch c (evalNodes A f+weightedEval c w (-p)) G x inputStop.val := by
    intro x
    apply (blockMatch_read_congr (w:=f.eval x • (1:Fin 18→K)+(-p.eval x) • w) (by
      intro i hi label
      simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply]
      change f.eval (c i)+(-p).eval (c i)*w i=
        (f.eval x • (1:Fin 18→K)) i+((-p.eval x) • w) i
      simp only [label,eval_neg,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one])).mpr
    by_cases xm : x∈M
    · by_cases seen : x∈sharpModelOpened A b M inputStop
      · apply (blockMatch_two_feature_read_with_tie (tied inputStop ie x xm)
          (modelRead inputStop ie x xm seen) _ _).mpr
        rw [read x seen,add_neg_cancel]
      · obtain ⟨z,wz⟩ := bothHidden x xm seen
        exact blockMatch_add_read (blockMatch_smul_read _ z) (blockMatch_smul_read _ wz)
    · have sm := scalar inputStop ie f f0 x xm
      by_cases seen : x∈sharpNonmodelMarked A b w M inputStop
      · rwa [marks x seen,neg_zero,zero_smul,add_zero]
      · have wm : blockMatch c w G x inputStop.val :=
          not_not.mp (fun h=>seen (mem_sharpNonmodelMarked.mpr ⟨xm,h⟩))
        exact blockMatch_add_read sm (blockMatch_smul_read _ wm)
  have dp : (-p).degree<(r:WithBot ℕ) := by
    rw [degree_neg]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr pd)
  obtain ⟨v,vU,P,degree,trace⟩ := actual_spread_mixed_prefix_mask_payment strict ho f6
    step (late.mono (oe.trans T.measured)) line pure head f (-p) fd dp paid
  have qD : P.natDegree ≤ r := by
    by_cases z : P=0
    · simp [z]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt z).mpr degree)
  refine ⟨P,qD,?_,?_⟩
  · intro x seen
    have xm := (mem_sharpModelOpened.mp seen).1
    have rel := (blockMatch_two_feature_read_with_tie (tied outputStop oe x xm)
      (modelRead outputStop oe x xm seen) _ _).mp
      (all_raw_paid_global_trace_late_block_read vU trace x)
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using rel)
  · intro x seen
    obtain ⟨xm,active⟩ := mem_sharpNonmodelMarked.mp seen
    let j := primitive f
    have j0 : j.eval 0=0 := by rw [←coeff_zero_eq_eval_zero]; exact primitive_coeff_zero f
    have s := scalar outputStop oe j j0 x xm
    have mix := all_raw_paid_global_trace_late_block_read vU trace x
    by_contra live
    apply active
    have tt := blockMatch_sub_read s mix
    have e : (j.eval x • (1:Fin 18→K))-(j.eval x • (1:Fin 18→K)+(-P.eval x) • w)=
        P.eval x • w := by rw [neg_smul]; abel
    rw [e] at tt
    exact (blockMatch_nonzero_smul_read live).mp tt

#print axioms actual_spread_qzero_paid_before_fifth
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
