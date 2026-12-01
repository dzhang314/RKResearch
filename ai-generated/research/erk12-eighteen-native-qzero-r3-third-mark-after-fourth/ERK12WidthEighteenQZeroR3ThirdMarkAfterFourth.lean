module
public import ERK12WidthEighteenClockMarkState
public import ERK12WidthEighteenFreeModelKeepsTies
public import ERK12NativeOneFreeTwoPaidInputs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Actual length-three Q=0: no third nonmodel head mark can
occur while the last model is still free and the other four are
already observed. The two old marks exhaust all prior foreign
failures; the last model is eventually observed in the actual
measured cut. Both numeric 0 and 1 are admitted as true marks. -/
theorem actual_qzero_rank_three_third_mark_after_fourth_false
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    {cut inputStop outputStop : Fin 18} (oe : outputStop ≤ cut)
    (step : outputStop.val=inputStop.val+1)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {w : Fin 18→K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M B : Finset K) (five : M.card=5) (two : B.card=2)
    (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    {γ a : K} (γM : γ ∈ M) (aD : originalLobattoClockD a ≠ 0) (aB : a ∉ B)
    (freeγ : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ inputStop.val)
    (eventualγ : ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ cut.val)
    (seenOthers : ∀ x ∈ M,x ≠ γ→
      ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x inputStop.val)
    (oldMarks : ∀ x ∈ B,originalLobattoClockD x ≠ 0 ∧
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) x inputStop.val)
    (noOtherMarks : ∀ x : K,originalLobattoClockD x ≠ 0→x ∉ B→
      blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) x inputStop.val)
    (newMark : ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a outputStop.val) :
    False := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  have prev : inputStop ≤ outputStop := by
    change inputStop.val ≤ outputStop.val
    rw [step]
    exact Nat.le_succ _
  have ie := prev.trans oe
  have γroot := (model γ).mp γM
  have x0 (x : K) (hx : x ∈ M) : x ≠ 0 := original_fixed_root_nonzero ((model x).mp hx)
  have aClock : c inputStop=a := by
    apply clock_of_first_failed_actual_read inputStop (noOtherMarks a aD aB)
    rwa [←step]
  have tied (x : K) (hx : x ∈ M) (xγ : x ≠ γ) :
      ∃ z : K,z ≠ 0 ∧ blockMatch c (1-z • w) U x inputStop.val ∧
        blockMatch c (1-z • w) U x outputStop.val ∧
        ¬blockMatch c w U x outputStop.val := by
    obtain ⟨z,z0,old,active⟩ := actual_qzero_seen_model_tie_while_another_free strict ho f6 allRaw
      ie late line head core Qzero γroot ((model x).mp hx) freeγ (seenOthers x hx xγ)
    refine ⟨z,z0,old,?_,fun invisible=>active (blockMatch_of_earlier_prefix prev invisible)⟩
    by_contra fail
    have fail' : ¬blockMatch c (1-z • w) U x (inputStop.val+1) := by rw [←step]; exact fail
    have bad := aClock.symm.trans (clock_of_first_failed_actual_read inputStop old fail')
    exact aD (by rw [bad]; exact (model x).mp hx)
  choose zz zz0 oldTie newTie visible using tied
  let z (x : K) : K := if hx : x ∈ M ∧ x ≠ γ then zz x hx.1 hx.2 else 0
  have zn (x : K) (hx : x ∈ M) (xγ : x ≠ γ) : z x ≠ 0 := by
    simpa only [z,dif_pos (show x ∈ M ∧ x ≠ γ from ⟨hx,xγ⟩)] using zz0 x hx xγ
  have ot (x : K) (hx : x ∈ M) (xγ : x ≠ γ) :
      blockMatch c (1-z x • w) U x inputStop.val := by
    simpa only [z,dif_pos (show x ∈ M ∧ x ≠ γ from ⟨hx,xγ⟩)] using oldTie x hx xγ
  have nt (x : K) (hx : x ∈ M) (xγ : x ≠ γ) :
      blockMatch c (1-z x • w) U x outputStop.val := by
    simpa only [z,dif_pos (show x ∈ M ∧ x ≠ γ from ⟨hx,xγ⟩)] using newTie x hx xγ
  have γhead := actual_qzero_future_model_opening_keeps_its_head_free strict ho f6 allRaw ie late
    line head core Qzero γroot freeγ eventualγ
  let P := finiteClockFactors B
  let Z (x : K) : K := if x=γ then 0 else P.eval x/z x
  let f := anchoredGridInput M Z 1
  let ψ := cardinalInput γ
  have fd := anchored_grid_input_degree M five Z 1
  have f0 := anchored_grid_input_zero M Z 1
  have fγ : f.eval γ=0 := by
    have e := anchored_grid_input_val M Z 1 γM (x0 γ γM)
    simpa only [f,Z,ite_eq_left rfl,zero_mul] using e
  have fT (x : K) (xm : x ∈ M) (xγ : x ≠ γ) : f.eval x=P.eval x/z x := by
    have e := anchored_grid_input_val M Z 1 xm (x0 x xm)
    simpa only [f,Z,ite_eq_right xγ,eval_one,mul_one] using e
  have fLive (x : K) (xm : x ∈ M) (xγ : x ≠ γ) : f.eval x ≠ 0 := by
    rw [fT x xm xγ]
    exact div_ne_zero (finite_clock_factors_eval_nonzero B
      (fun bM=>(oldMarks x bM).1 ((model x).mp xm))) (zn x xm xγ)
  have pd : (-P).degree<(3:WithBot ℕ) := by
    rw [degree_neg]
    have e : P.natDegree=2 := (finite_clock_factors_degree B).trans two
    exact (natDegree_le_iff_degree_le.mp e.le).trans_lt (by decide)
  have scalar (n : Fin 18) (le : n ≤ cut) (q : K[X]) (q0 : q.eval 0=0)
      (x : K) (xd : originalLobattoClockD x ≠ 0) :
      blockMatch c (q.eval x • (1:Fin 18→K)) U x n.val := by
    by_cases off : x=0
    · rw [off,q0,zero_smul]
      exact blockMatch_zero_read
    · exact blockMatch_smul_read _ (actual_qzero_nonmodel_constant_matches core (late.mono le) Qzero off xd)
  have inputGood : ∀ x : K,blockMatch c (evalNodes A f+weightedEval c w (-P)) U x inputStop.val := by
    intro x
    apply (blockMatch_read_congr (w:=f.eval x • (1:Fin 18→K)+(-P.eval x) • w) (by
      intro i hi same
      simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply]
      change f.eval (c i)+(-P).eval (c i)*w i=
        (f.eval x • (1:Fin 18→K)) i+((-P.eval x) • w) i
      simp only [same,eval_neg,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one])).mpr
    by_cases xm : x ∈ M
    · by_cases xγ : x=γ
      · rw [xγ,fγ,zero_smul,zero_add]
        exact blockMatch_smul_read _ γhead
      · have hx : f.eval x*z x+(-P.eval x)=0 := by
          rw [fT x xm xγ,div_mul_cancel₀ _ (zn x xm xγ),add_neg_cancel]
        -- To construct the matched input, only the forward
        -- implication from its exact tie coefficient is needed.
        have fit := blockMatch_smul_read (f.eval x) (ot x xm xγ)
        have e : f.eval x • (1-z x • w)=f.eval x • (1:Fin 18→K)+(-P.eval x) • w := by
          funext i
          simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul]
          linear_combination -(w i)*hx
        rwa [e] at fit
    · have xd : originalLobattoClockD x ≠ 0 := fun h=>xm ((model x).mpr h)
      have clear := scalar inputStop ie f f0 x xd
      by_cases xb : x ∈ B
      · have e : P.eval x=0 := finite_clock_factors_eval_zero B xb
        rw [e,neg_zero,zero_smul,add_zero]
        exact clear
      · exact blockMatch_add_read clear (blockMatch_smul_read _ (noOtherMarks x xd xb))
  have afterRead (q : K[X]) {v : Fin 18→K} (vU : v∈U)
      {Q : K[X]} (Qd : Q.degree<(4:WithBot ℕ))
      (trace : ∀ i : Fin 18,i<outputStop → (primitive q).eval (c i)=v i+Q.eval (c i)*w i) :
      ∃ k : K,∀ x ∈ M,x ≠ γ→(primitive q).eval x=k*(x-a)*f.eval x := by
    let J := primitive q
    have J0 : J.eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
    have newSize : (insert a B).card=3 := by rw [Finset.card_insert_of_notMem aB,two]
    have Q3 : Q.natDegree ≤ 3 := by
      by_cases nz : Q=0
      · simp [nz]
      · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt nz).mpr Qd)
    have van (x : K) (hx : x ∈ insert a B) : Q.eval x=0 := by
      have newDebit : originalLobattoClockD x ≠ 0 ∧ ¬blockMatch c w U x outputStop.val := by
        rcases Finset.mem_insert.mp hx with h|h
        · subst x
          exact ⟨aD,newMark⟩
        · exact ⟨(oldMarks x h).1,
            fun quiet=>(oldMarks x h).2 (blockMatch_of_earlier_prefix prev quiet)⟩
      have base := scalar outputStop oe J J0 x newDebit.1
      have combo := all_raw_paid_global_trace_late_block_read vU trace x
      by_contra nz
      have dif := blockMatch_sub_read base combo
      have eq : (J.eval x • (1:Fin 18→K))-
          (J.eval x • (1:Fin 18→K)+(-Q.eval x) • w)=Q.eval x • w := by
        funext i
        simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
        ring
      change blockMatch c ((J.eval x • (1:Fin 18→K))-
          (J.eval x • (1:Fin 18→K)+(-Q.eval x) • w)) U x outputStop.val at dif
      rw [eq] at dif
      exact newDebit.2 ((blockMatch_nonzero_smul_read nz).mp dif)
    obtain ⟨T,td,rep⟩ := finite_clock_factors_divide_paid_polynomial (insert a B) Q (s:=0)
      (by simpa only [newSize,add_zero] using Q3) van
    let k := T.coeff 0
    have T0 : T=Polynomial.C k := eq_C_of_natDegree_eq_zero (by omega)
    refine ⟨k,fun x xm xγ=>?_⟩
    have combo := all_raw_paid_global_trace_late_block_read vU trace x
    have eq := (blockMatch_two_feature_read_with_tie (nt x xm xγ) (visible x xm xγ) _ _).mp combo
    have value : (primitive q).eval x=Q.eval x/z x :=
      (eq_div_iff (zn x xm xγ)).mpr (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using eq))
    rw [value,rep,T0,finite_clock_factors_insert B aB,fT x xm xγ]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    change ((x-a)*P.eval x*k)/z x=k*(x-a)*(P.eval x/z x)
    ring
  obtain ⟨vf,hvf,F,Fd,Ftrace⟩ := actual_all_raw_mixed_prefix_mask_payment strict ho f6 allRaw
    step.le (late.mono oe) line pure head f (-P) fd pd inputGood
  obtain ⟨vg,hvg,G,Gd,Gtrace⟩ := actual_qzero_free_cardinal_next_step
    strict ho f6 allRaw ie oe step.le late line head core Qzero γroot freeγ
  obtain ⟨p,payF⟩ := afterRead f hvf Fd Ftrace
  obtain ⟨q,payG⟩ := afterRead ψ hvg Gd Gtrace
  have q0 : q ≠ 0 := by
    intro small
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(M.erase γ).card by rw [Finset.card_erase_of_mem γM,five]; decide)
    have xm := Finset.mem_of_mem_erase hx
    have e := payG x xm (Finset.ne_of_mem_erase hx)
    rw [small,zero_mul,zero_mul] at e
    exact cardinal_input_primitive_nonzero γ x γroot ((model x).mp xm) e
  exact one_free_two_paid_inputs_false M five (fun x hx=>(model x).mp hx) γM a f ψ fd
    (cardinal_input_degree γ) f0 (cardinal_input_anchored γ) fLive
    (fun x hx xγ=>cardinal_input_other_zero γ x xγ γroot ((model x).mp hx))
    p q q0 payF payG

#print axioms actual_qzero_rank_three_third_mark_after_fourth_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
