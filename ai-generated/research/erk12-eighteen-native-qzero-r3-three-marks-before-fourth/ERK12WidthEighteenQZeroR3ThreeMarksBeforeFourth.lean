module
public import ERK12WidthEighteenClockMarkState
public import ERK12NativeTwoFreeCardinalColumns
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Two free literal model cardinals cannot pass the physical
fourth opening once three distinct genuine nonmodel head marks
have been paid. Numeric zero may be one of those marks, and
rows after the measured cut are never used. -/
theorem actual_qzero_rank_three_two_free_after_three_marks_false
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    {cut inputStop outputStop : Fin 18} (oe : outputStop ≤ cut)
    (step : outputStop.val=inputStop.val+1)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {w : Fin 18→K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (marks observed : Finset K) (three : marks.card=3) (four : observed.card=4)
    (marksRead : ∀ x ∈ marks,originalLobattoClockD x ≠ 0 ∧
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) x inputStop.val)
    (observedRead : ∀ x ∈ observed,originalLobattoClockD x=0 ∧
      ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x outputStop.val)
    {γ δ : K} (γr : originalLobattoClockD γ=0) (δr : originalLobattoClockD δ=0)
    (different : γ ≠ δ)
    (freeγ : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ inputStop.val)
    (freeδ : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) δ inputStop.val) :
    False := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  have oLe : inputStop ≤ outputStop := by
    change inputStop.val ≤ outputStop.val
    rw [step]
    exact Nat.le_succ _
  have iLe := oLe.trans oe
  let j (t : K) := primitive (cardinalInput t)
  have every (t : K) (root : originalLobattoClockD t=0)
      (free : blockMatch c 1 U t inputStop.val) :
      ∃ k : K,k ≠ 0 ∧ ∀ x : K,
        blockMatch c ((j t).eval x • (1:Fin 18→K)+(-(k*(finiteClockFactors marks).eval x)) • w)
          U x outputStop.val := by
    obtain ⟨v,hv,P,Pd,trace⟩ := actual_qzero_free_cardinal_next_step strict ho f6 allRaw iLe
      oe step.le late line head core Qzero root free
    have deg : P.natDegree ≤ 3 := by
      by_cases zp : P=0
      · simp [zp]
      · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt zp).mpr Pd)
    have read (x : K) : blockMatch c ((j t).eval x • (1:Fin 18→K)+(-P.eval x) • w) U x outputStop.val :=
      all_raw_paid_global_trace_late_block_read hv trace x
    have atZero : (j t).eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
    have kills (x : K) (xm : x ∈ marks) : P.eval x=0 := by
      obtain ⟨notRoot,headSeen⟩ := marksRead x xm
      have visible : ¬blockMatch c w U x outputStop.val :=
        fun check=>headSeen (blockMatch_of_earlier_prefix oLe check)
      have scalar : blockMatch c ((j t).eval x • (1:Fin 18→K)) U x outputStop.val := by
        by_cases x0 : x=0
        · rw [x0,atZero,zero_smul]
          exact blockMatch_zero_read
        · exact blockMatch_smul_read _ (actual_qzero_nonmodel_constant_matches
            core (late.mono oe) Qzero x0 notRoot)
      by_contra nz
      have both := blockMatch_sub_read scalar (read x)
      have eq : ((j t).eval x • (1:Fin 18→K))-((j t).eval x • (1:Fin 18→K)+(-P.eval x) • w)=
          P.eval x • w := by
        funext i
        simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
        ring
      rw [eq] at both
      exact visible ((blockMatch_nonzero_smul_read nz).mp both)
    obtain ⟨Q,qd,rep⟩ := finite_clock_factors_divide_paid_polynomial marks P (s:=0)
      (by simpa only [three,add_zero] using deg) kills
    let k := Q.coeff 0
    have const : Q=Polynomial.C k := eq_C_of_natDegree_eq_zero (by omega)
    have feature (x : K) : P.eval x=k*(finiteClockFactors marks).eval x := by rw [rep,const,eval_mul,eval_C,mul_comm]
    have k0 : k ≠ 0 := by
      intro kn
      obtain ⟨x,xm⟩ := Finset.card_pos.mp (show 0<observed.card by rw [four]; decide)
      have m := read x
      rw [feature x,kn,zero_mul,neg_zero,zero_smul,add_zero] at m
      obtain ⟨xr,seen⟩ := observedRead x xm
      exact seen ((blockMatch_nonzero_smul_read (cardinal_input_primitive_nonzero t x root xr)).mp m)
    refine ⟨k,k0,fun x=>?_⟩
    have e := read x
    rwa [feature x] at e
  obtain ⟨kγ,_,readγ⟩ := every γ γr freeγ
  obtain ⟨kδ,kδ0,readδ⟩ := every δ δr freeδ
  apply two_literal_cardinal_primitive_columns_independent_on_four observed four
    (fun x hx=>(observedRead x hx).1) γr δr different (a:=kδ) (b:=-kγ) kδ0
  intro x hx
  have via := blockMatch_add_read (blockMatch_smul_read kδ (readγ x)) (blockMatch_smul_read (-kγ) (readδ x))
  have eq :
      kδ • ((j γ).eval x • (1:Fin 18→K)+(-(kγ*(finiteClockFactors marks).eval x)) • w)+
      (-kγ) • ((j δ).eval x • (1:Fin 18→K)+(-(kδ*(finiteClockFactors marks).eval x)) • w)=
        (kδ*(j γ).eval x+(-kγ)*(j δ).eval x) • (1:Fin 18→K) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    ring
  rw [eq] at via
  by_contra nz
  exact (observedRead x hx).2 ((blockMatch_nonzero_smul_read nz).mp via)

#print axioms actual_qzero_rank_three_two_free_after_three_marks_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
