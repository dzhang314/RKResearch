module
public import ERK12WidthEighteenQZeroR3TwoMarksTiming
public import ERK12WidthEighteenFreeModelKeepsTies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def sharpSecondMarkInputWeight {w : Fin 18 → K} {cut : Fin 18}
    {M : Finset K} {T : SharpRankThreeLiteralFifth A b w cut M}
    (E : SharpRankThreeTwoMarksTiming T) (x : K) : K :=
  if x=nodes A T.frame.lastOpening then 0 else
    (finiteClockFactors (sharpNonmodelMarked A b w M E.markIn)).eval x/T.frame.slope x

theorem sharp_second_mark_weight_free_zero {w : Fin 18 → K} {cut : Fin 18}
    {M : Finset K} {T : SharpRankThreeLiteralFifth A b w cut M}
    (E : SharpRankThreeTwoMarksTiming T) :
    sharpSecondMarkInputWeight E (nodes A T.frame.lastOpening)=0 := by
  simp [sharpSecondMarkInputWeight]

theorem sharp_second_mark_weight_peer_nonzero {w : Fin 18 → K} {cut : Fin 18}
    {M : Finset K} {T : SharpRankThreeLiteralFifth A b w cut M}
    (E : SharpRankThreeTwoMarksTiming T) {x : K} (xm : x ∈ M)
    (xγ : x ≠ nodes A T.frame.lastOpening) :
    sharpSecondMarkInputWeight E x≠0 := by
  rw [sharpSecondMarkInputWeight,if_neg xγ]
  exact div_ne_zero (finite_clock_factors_eval_nonzero _
    (fun seen=>(mem_sharpNonmodelMarked.mp seen).1 xm)) (T.frame.nonzero x xm)

/-- If the second mark follows the actual fourth opening, its
literal one-row primitive payment leaves the fifth model axis
free and multiplies the tied affine reads by exactly its true
nonmodel clock factor. All actual predecessor rows are kept. -/
theorem actual_qzero_rank_three_second_mark_linear_shift_payment
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b) {cut : Fin 18}
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18 → K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    {T : SharpRankThreeLiteralFifth A b w cut M}
    (E : SharpRankThreeTwoMarksTiming T) (later : E.fourthOut ≤ E.markIn)
    (f P : K[X]) (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0) (pd : P.natDegree ≤ 1)
    (fits : ∀ x ∈ M,x ≠ nodes A T.frame.lastOpening →
      f.eval x=sharpSecondMarkInputWeight E x*P.eval x) :
    ∃ Q : K[X],Q.natDegree ≤ 1 ∧ ∀ x ∈ M,x ≠ nodes A T.frame.lastOpening →
      (primitive f).eval x=(x-nodes A E.markIn)*sharpSecondMarkInputWeight E x*Q.eval x := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let i := E.markIn
  let o := E.markOut
  let γ := c T.frame.lastOpening
  let a := c i
  let B := sharpNonmodelMarked A b w M i
  let p := finiteClockFactors B*P
  have wrep (x : K) (h : x ≠ γ) :
      sharpSecondMarkInputWeight E x=(finiteClockFactors B).eval x/T.frame.slope x := by
    have literal : x ≠ nodes A T.frame.lastOpening := h
    rw [sharpSecondMarkInputWeight,if_neg literal] <;> rfl
  have io : i ≤ o := by change i.val ≤ o.val; rw [E.markStep]; exact Nat.le_succ _
  have endLE : T.frame.lastOpening ≤ T.frame.base := by
    change T.frame.lastOpening.val ≤ T.frame.base.val
    rw [T.frame.step]
    exact Nat.le_succ _
  have ob := E.markEarly.trans endLE
  have ib := io.trans ob
  have oc := ob.trans T.frame.measured
  have ic := io.trans oc
  have gfree : blockMatch c 1 U γ i.val :=
    blockMatch_of_earlier_prefix (io.trans E.markEarly) T.freeBefore
  have gseen : ¬blockMatch c 1 U γ cut.val := by
    intro hidden
    have opened : γ ∈ sharpModelOpened A b M T.frame.base := by
      rw [T.frame.modelOpenings]
      exact T.clockMem
    exact (mem_sharpModelOpened.mp opened).2 (blockMatch_of_earlier_prefix T.frame.measured hidden)
  have ghead := actual_qzero_future_model_opening_keeps_its_head_free strict ho f6 allRaw ic
    late line head core Qzero ((model γ).mp T.clockMem) gfree gseen
  have peer (n : Fin 18) (lo : E.fourthOut ≤ n) (hi : n ≤ T.frame.base)
      (x : K) (xm : x ∈ M) (xγ : x ≠ γ) :
      blockMatch c (1-T.frame.slope x • w) U x n.val ∧ ¬blockMatch c w U x n.val := by
    have tie := blockMatch_of_earlier_prefix hi (T.frame.tied x xm).1
    refine ⟨tie,fun invisible=>?_⟩
    have op : x ∈ sharpModelOpened A b M E.fourthOut := by
      rw [E.newModels]
      exact Finset.mem_erase.mpr ⟨xγ,xm⟩
    have v := blockMatch_add_read tie (blockMatch_smul_read (T.frame.slope x) invisible)
    rw [sub_add_cancel] at v
    exact (mem_sharpModelOpened.mp op).2 (blockMatch_of_earlier_prefix lo v)
  have pD : (-p).degree < (3:WithBot ℕ) := by
    rw [degree_neg]
    have h := natDegree_mul_le (p:=finiteClockFactors B) (q:=P)
    rw [finite_clock_factors_degree,show B.card=1 from E.firstMarkCount] at h
    change p.natDegree ≤ 1+P.natDegree at h
    have po : p.natDegree < 3 := by omega
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr po)
  have scalar (n : Fin 18) (nc : n ≤ cut) (I : K[X]) (I0 : I.eval 0=0)
      (x : K) (xm : x ∉ M) :
      blockMatch c (I.eval x • (1:Fin 18→K)) U x n.val := by
    by_cases z : x=0
    · rw [z,I0,zero_smul]; exact blockMatch_zero_read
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
        exact blockMatch_add_read (blockMatch_smul_read _ gfree) (blockMatch_smul_read _ ghead)
      · obtain ⟨tie,v⟩ := peer i later ib x xm xγ
        apply (blockMatch_two_feature_read_with_tie tie v _ _).mpr
        rw [fits x xm xγ,show p.eval x=(finiteClockFactors B).eval x*P.eval x from eval_mul]
        rw [wrep x xγ]
        field_simp [T.frame.nonzero x xm] <;> ring
    · have clear := scalar i ic f f0 x xm
      by_cases active : x ∈ B
      · have key : p.eval x=0 := by
          change (finiteClockFactors B*P).eval x=0
          rw [eval_mul,finite_clock_factors_eval_zero B active,zero_mul]
        rw [key,neg_zero,zero_smul,add_zero]
        exact clear
      · have wfree : blockMatch c w U x i.val :=
          not_not.mp (fun h=>active (mem_sharpNonmodelMarked.mpr ⟨xm,h⟩))
        exact blockMatch_add_read clear (blockMatch_smul_read _ wfree)
  obtain ⟨v,vU,Q,Qd,trace⟩ := actual_all_raw_mixed_prefix_mask_payment strict ho f6 allRaw
    E.markStep.le (late.mono oc) line pure head f (-p) fd pD old
  let J := primitive f
  have J0 : J.eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have q3 : Q.natDegree ≤ 3 := by
    by_cases zq : Q=0
    · simp [zq]
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt zq).mpr Qd)
  have killed (x : K) (xb : x ∈ insert a B) : Q.eval x=0 := by
    have seen : x ∈ sharpNonmodelMarked A b w M o := by
      rw [E.secondMarkSet]
      exact xb
    have read := mem_sharpNonmodelMarked.mp seen
    have clear := scalar o oc J J0 x read.1
    have combo := all_raw_paid_global_trace_late_block_read vU trace x
    by_contra noz
    have h := blockMatch_sub_read clear combo
    have e : (J.eval x • (1:Fin 18→K))-(J.eval x • (1:Fin 18→K)+(-Q.eval x) • w)=Q.eval x • w := by
      funext j
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
      ring
    rw [e] at h
    exact read.2 ((blockMatch_nonzero_smul_read noz).mp h)
  have new2 : (insert a B).card=2 := by
    rw [Finset.card_insert_of_notMem E.freshMark,show B.card=1 from E.firstMarkCount]
  obtain ⟨out,od,fac⟩ := finite_clock_factors_divide_paid_polynomial (insert a B) Q (s:=1)
    (by rw [new2]; exact q3) killed
  refine ⟨out,od,fun x xm xγ=>?_⟩
  have combo := all_raw_paid_global_trace_late_block_read vU trace x
  obtain ⟨tie,vis⟩ := peer o (later.trans io) ob x xm xγ
  have rel := (blockMatch_two_feature_read_with_tie tie vis _ _).mp combo
  have pay := sub_eq_zero.mp (show J.eval x*T.frame.slope x-Q.eval x=0 by
    simpa only [sub_eq_add_neg] using rel)
  have eq := (eq_div_iff (T.frame.nonzero x xm)).mpr pay
  change J.eval x=(x-a)*sharpSecondMarkInputWeight E x*out.eval x
  rw [eq,fac,finite_clock_factors_insert B E.freshMark,eval_mul,eval_mul,eval_sub,eval_X,eval_C]
  rw [wrep x xγ]
  ring

#print axioms actual_qzero_rank_three_second_mark_linear_shift_payment
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
