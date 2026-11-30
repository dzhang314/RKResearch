module
public import ERK12WidthEighteenModelOpeningTies
public import ERK12WidthEighteenMixedPrefixMaskPayment
public import ERKNativeFiniteClockFactors
public import ERK12NativeAnchoredScalarAdvance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- After all genuine openings: B is precisely the completed
model labels or observed nonmodel head marks. An open model
still carries its original fixed opening tie; it is never refit. -/
structure SharpClockMarkState (A : Matrix (Fin 18) (Fin 18) K) (b w : Fin 18→K)
    (n : Fin 18) (M B : Finset K) (z : K→K) : Prop where
  completed : ∀ a ∈ M, a ∈ B → ∀ p q : K,
    blockMatch (nodes A) (p • (1:Fin 18→K)+q • w) (sharpRawAnchoredBalanced A b) a n.val →
      p=0 ∧ q=0
  tied : ∀ a ∈ M, a ∉ B →
    blockMatch (nodes A) (1-z a • w) (sharpRawAnchoredBalanced A b) a n.val ∧
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a n.val
  foreignMarked : ∀ a ∈ B, a ∉ M →
    ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a n.val
  foreignFree : ∀ a ∉ B, a ∉ M →
    blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a n.val

theorem all_raw_paid_global_trace_late_block_read
    {cut : Fin 18} {v w : Fin 18→K} {f P : K[X]}
    (hv : v ∈ sharpRawAnchoredBalanced A b)
    (trace : ∀ i : Fin 18,i<cut → (primitive f).eval (nodes A i)=v i+P.eval (nodes A i)*w i)
    (a : K) :
    blockMatch (nodes A) ((primitive f).eval a • (1:Fin 18→K)+(-P.eval a) • w)
      (sharpRawAnchoredBalanced A b) a cut.val := by
  refine ⟨v,hv,fun i hi atA=>?_⟩
  have e := trace i hi
  rw [atA] at e
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  linear_combination -e

private theorem zero_head_combo_from_read
    {G : Submodule K (Fin 18→K)} {c w : Fin 18→K} {a p q : K} {n : ℕ}
    (scalar : blockMatch c (p • (1:Fin 18→K)) G a n)
    (combo : blockMatch c (p • (1:Fin 18→K)+(-q) • w) G a n)
    (live : ¬blockMatch c w G a n) : q=0 := by
  by_contra q0
  apply live
  have paid := blockMatch_sub_read scalar combo
  have e : (p • (1:Fin 18→K))-(p • (1:Fin 18→K)+(-q) • w)=q • w := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    ring
  rw [e] at paid
  exact (blockMatch_nonzero_smul_read q0).mp paid

variable [CharZero K]

/-- Exactly one new actual mark/model completion pays the new
scalar factor, without assuming how the real mark states arose.
This theorem will be used for both first completion and its
very next event, including an actual missing model. -/
theorem actual_rank_four_qzero_paid_mark_step
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    {cut inputStop outputStop : Fin 18} (ie : inputStop ≤ cut) (oe : outputStop ≤ cut)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {w : Fin 18→K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 4)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (4+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M B : Finset K} (five : M.card=5) (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (x0 : ∀ x ∈ M,x ≠ 0) {z : K→K} (support : ∀ x ∈ M,z x ≠ 0)
    {a : K} (fresh : a ∉ B) {s : ℕ} (degree : B.card+s=3)
    (old : SharpClockMarkState A b w inputStop M B z)
    (new : SharpClockMarkState A b w outputStop M (insert a B) z) :
    let Z := fun x : K=>(finiteClockFactors B).eval x/(z x)
    ∀ P : K[X],P.natDegree ≤ s → ∃ Q : K[X],Q.natDegree ≤ s ∧
      ∀ x ∈ M,(primitive (anchoredGridInput M Z P)).eval x=(x-a)*Z x*Q.eval x := by
  dsimp only
  let G := sharpRawAnchoredBalanced A b
  let c := nodes A
  let Z := fun x : K=>(finiteClockFactors B).eval x/(z x)
  intro P pd
  let f := anchoredGridInput M Z P
  let p := finiteClockFactors B*P
  have fEval (x : K) (hx : x ∈ M) : f.eval x=Z x*P.eval x :=
    anchored_grid_input_val M Z P hx (x0 x hx)
  have degreeP : p.natDegree ≤ 3 := by
    have h := natDegree_mul_le (p:=finiteClockFactors B) (q:=P)
    rw [finite_clock_factors_degree] at h
    exact h.trans (by omega)
  have pD : (-p).degree<(4:WithBot ℕ) := by
    rw [degree_neg]
    exact (natDegree_le_iff_degree_le.mp degreeP).trans_lt (by decide)
  have pBorn (y : K) (hy : y ∈ B) : p.eval y=0 := by
    change (finiteClockFactors B*P).eval y=0
    rw [eval_mul,finite_clock_factors_eval_zero B hy,zero_mul]
  have pTie (y : K) (hy : y ∈ M) : f.eval y*z y=p.eval y := by
    have read : p.eval y=(finiteClockFactors B).eval y*P.eval y := eval_mul
    rw [fEval y hy,read]
    dsimp only [Z]
    field_simp [support y hy] <;> ring
  have scalar (n : Fin 18) (le : n ≤ cut) (h : K[X]) (h0 : h.eval 0=0)
      (x : K) (xm : x ∉ M) :
      blockMatch c (h.eval x • (1:Fin 18→K)) G x n.val := by
    by_cases z0 : x=0
    · rw [z0,h0,zero_smul]
      exact blockMatch_zero_read
    · have clear := actual_qzero_nonmodel_constant_matches core (late.mono le) Qzero z0
        (fun r=>xm ((model _).mpr r))
      exact blockMatch_smul_read _ clear
  have paid : ∀ y : K,blockMatch c (evalNodes A f+weightedEval c w (-p)) G y inputStop.val := by
    intro y
    apply (blockMatch_read_congr (w:=f.eval y • (1:Fin 18→K)+(-p.eval y) • w) (by
      intro i hi label
      simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply]
      change f.eval (c i)+(-p).eval (c i)*w i=
        (f.eval y • (1:Fin 18→K)) i+((-p.eval y) • w) i
      simp only [label,eval_neg,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one])).mpr
    by_cases ym : y ∈ M
    · by_cases yb : y ∈ B
      · have hz : f.eval y=0 := by
          rw [fEval y ym]
          change ((finiteClockFactors B).eval y / z y)*P.eval y=0
          rw [finite_clock_factors_eval_zero B yb,zero_div,zero_mul]
        rw [hz,pBorn y yb,neg_zero,zero_smul,zero_smul,add_zero]
        exact blockMatch_zero_read
      · obtain ⟨tie,vis⟩ := old.tied y ym yb
        apply (blockMatch_two_feature_read_with_tie tie vis _ _).mpr
        rw [pTie y ym,add_neg_cancel]
    · have scalarMatch := scalar inputStop ie f (anchored_grid_input_zero M Z P) y ym
      by_cases yb : y ∈ B
      · rw [pBorn y yb,neg_zero,zero_smul,add_zero]
        exact scalarMatch
      · exact blockMatch_add_read scalarMatch (blockMatch_smul_read _ (old.foreignFree y yb ym))
  obtain ⟨v,hv,Q,QD,trace⟩ :=
    actual_all_raw_mixed_prefix_mask_payment strict ho f6 allRaw step (late.mono oe)
      line pure head f (-p) (anchored_grid_input_degree M five Z P) pD paid
  let j := primitive f
  have j0 : j.eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have q4 : Q.natDegree ≤ 4 := by
    by_cases zq : Q=0
    · simp [zq]
    · apply Nat.lt_succ_iff.mp
      exact (natDegree_lt_iff_degree_lt zq).mpr QD
  have killed (y : K) (yb : y ∈ insert a B) : Q.eval y=0 := by
    have combo := all_raw_paid_global_trace_late_block_read hv trace y
    by_cases ym : y ∈ M
    · have h := (new.completed y ym yb _ _ combo).2
      exact neg_eq_zero.mp h
    · exact zero_head_combo_from_read (scalar outputStop oe j j0 y ym) combo (new.foreignMarked y yb ym)
  have bcard : (insert a B).card+s=4 := by rw [Finset.card_insert_of_notMem fresh]; omega
  obtain ⟨T,td,rep⟩ := finite_clock_factors_divide_paid_polynomial (insert a B) Q (s:=s)
    (by rwa [bcard]) killed
  refine ⟨T,td,fun x hx=>?_⟩
  have reread (x : K) (hx : x ∈ M) : j.eval x=Q.eval x/z x := by
    have combo := all_raw_paid_global_trace_late_block_read hv trace x
    by_cases here : x ∈ insert a B
    · rw [(new.completed x hx here _ _ combo).1,killed x here,zero_div]
    · obtain ⟨tie,vis⟩ := new.tied x hx here
      have linear := (blockMatch_two_feature_read_with_tie tie vis _ _).mp combo
      exact (eq_div_iff (support x hx)).mpr (sub_eq_zero.mp (by
        simpa only [sub_eq_add_neg] using linear))
  change j.eval x=(x-a)*Z x*T.eval x
  rw [reread x hx,rep,finite_clock_factors_insert B fresh,eval_mul,eval_mul,eval_sub,eval_X,eval_C]
  dsimp only [Z]
  ring

#print axioms actual_rank_four_qzero_paid_mark_step
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
