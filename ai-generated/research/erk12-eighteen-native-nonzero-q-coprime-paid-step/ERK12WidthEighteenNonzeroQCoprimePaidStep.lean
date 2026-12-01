module
public import ERK12WidthEighteenNonzeroQLocalRead
public import ERK12WidthEighteenMixedPrefixMaskPayment
public import ERK12NativeCoprimeAnchoredNumerator
public import ERK12NativeAnchoredQuinticModelEquality
public import ERK12NativeAnchoredScalarAdvance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At a literal noncommon delayed-numerator event, pay the
full shifted primitive flag of the genuine surviving model
values. Its support is precisely the complement of the already
detected model labels. No assertion about size of support
or sign is included in this one-step rule. -/
theorem actual_delayed_coprime_paid_numerator_step
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    {cut inputStop outputStop : Fin 18} (ie : inputStop ≤ cut) (oe : outputStop ≤ cut)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α : K} {Q : K[X]} (core : g ∈ sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (r1 : 1 ≤ r) (qd : Q.natDegree ≤ r)
    {M B : Finset K} (five : M.card=5) (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (x0 : ∀ x ∈ M,x≠0) (guard : ∀ x ∈ M,Q.eval x≠0)
    {a : K} (fresh : a ∉ B) {s : ℕ} (size : B.card+s=r+4)
    (old : sharpCoprimeNumeratorEvents A b w Q inputStop=B)
    (new : sharpCoprimeNumeratorEvents A b w Q outputStop=insert a B) :
    let Z (x : K) := (x/Q.eval x)*(finiteClockFactors B).eval x
    ∀ P : K[X],P.natDegree ≤ s → ∃ R : K[X],R.natDegree ≤ s ∧
      ∀ x ∈ M,(primitive (anchoredGridInput M Z P)).eval x=(x-a)*Z x*R.eval x := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let Z (x : K) := (x/Q.eval x)*(finiteClockFactors B).eval x
  have noc (x : K) (_ : x≠0) (root : originalLobattoClockD x=0) : Q.eval x≠0 :=
    guard x ((model x).mpr root)
  intro P Pd
  let num := finiteClockFactors B*P
  have nD : num.natDegree ≤ r+4 := by
    have z := natDegree_mul_le (p:=finiteClockFactors B) (q:=P)
    rw [finite_clock_factors_degree] at z
    change num.natDegree ≤ B.card+P.natDegree at z
    omega
  obtain ⟨F,p,Fd,pd,rep⟩ := coprime_normalized_numerator_surjective M five
    (fun x hx=>(model x).mp hx) Q r1 qd guard num nD
  let f := (X:K[X])*F
  have fd : f.natDegree ≤ 5 := natDegree_mul_le_of_le (natDegree_X_le (R:=K)) Fd
  have f0 : f.eval 0=0 := by simp only [f,eval_mul,eval_X,zero_mul]
  have pD : p.degree < (r:WithBot ℕ) := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show p.natDegree<r by omega))
  have matchF : ∀ x : K,blockMatch c (evalNodes A f+weightedEval c w p) U x inputStop.val := by
    intro x
    apply (actual_coprime_normalized_numerator_read core (late.mono ie) rel noc f p
      (coprimeAnchoredNumerator Q F p) f0 (coprime_anchored_num_eval_cleared Q F p)
      (coprime_anchored_num_at_origin Q F p) x).mpr
    intro event
    rw [old] at event
    rw [←rep,show num=finiteClockFactors B*P from rfl,eval_mul,
      finite_clock_factors_eval_zero B event,zero_mul]
  obtain ⟨v,vU,R,Rd,trace⟩ := actual_all_raw_mixed_prefix_mask_payment strict ho f6 allRaw
    step (late.mono oe) line pure head f p fd pD matchF
  let j := primitive f
  have j0 : j.eval 0=0 := by rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  obtain ⟨G,Gd,jRep⟩ := primitive_anchored_factored_quintic F Fd
  change j=(X:K[X])*G at jRep
  let out := coprimeAnchoredNumerator Q G (-R)
  have rD : R.natDegree ≤ r := by
    by_cases z : R=0
    · simp [z]
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt z).mpr Rd)
  have outD : out.natDegree ≤ r+5 := coprime_anchored_num_degree Q G (-R) qd Gd
    (by rw [natDegree_neg]; exact Nat.add_le_add_right rD _)
  have reads (x : K) (seen : x∈insert a B) : out.eval x=0 := by
    have bm : blockMatch c (evalNodes A j+weightedEval c w (-R)) U x outputStop.val := by
      refine ⟨v,vU,fun i early _=>?_⟩
      have h := trace i early
      change j.eval (c i)=v i+R.eval (c i)*w i at h
      simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply,eval_neg]
      change v i=j.eval (c i)+(-R.eval (c i))*w i
      linear_combination -h
    have matchJ := (actual_coprime_normalized_numerator_read core (late.mono oe) rel noc j (-R)
      out j0 (by rw [jRep]; exact coprime_anchored_num_eval_cleared Q G (-R))
      (coprime_anchored_num_at_origin Q G (-R)) x).mp bm
    exact matchJ (by rw [new]; exact seen)
  have outRoom : (insert a B).card+s=r+5 := by rw [Finset.card_insert_of_notMem fresh]; omega
  obtain ⟨T,Td,Trep⟩ := finite_clock_factors_divide_paid_polynomial (insert a B) out (s:=s)
    (by rwa [outRoom]) reads
  have fRead (x : K) (xm : x∈M) : f.eval x=Z x*P.eval x := by
    have h := coprime_weighted_root_read (Q:=Q) (F:=F) (p:=p) ((model x).mp xm) (guard x xm)
    change f.eval x=(x/Q.eval x)*(coprimeAnchoredNumerator Q F p).eval x at h
    rw [←rep] at h
    change f.eval x=(x/Q.eval x)*(finiteClockFactors B*P).eval x at h
    rw [show (finiteClockFactors B*P).eval x=(finiteClockFactors B).eval x*P.eval x by
      simp only [eval_mul]] at h
    exact h.trans (by dsimp only [Z]; ring)
  have realInput : f=anchoredGridInput M Z P := by
    apply anchored_quintics_equal_of_five_model_reads M five x0 fd
      (anchored_grid_input_degree M five Z P) f0 (anchored_grid_input_zero M Z P)
    intro x xm
    rw [fRead x xm,anchored_grid_input_val M Z P xm (x0 x xm)]
  refine ⟨T,Td,fun x xm=>?_⟩
  have jRead : j.eval x=(x/Q.eval x)*out.eval x := by
    rw [jRep]
    exact coprime_weighted_root_read (Q:=Q) (F:=G) (p:=-R) ((model x).mp xm) (guard x xm)
  rw [←realInput,jRead,Trep,finite_clock_factors_insert B fresh,eval_mul,eval_mul,eval_sub,
    eval_X,eval_C]
  ring

#print axioms actual_delayed_coprime_paid_numerator_step
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
