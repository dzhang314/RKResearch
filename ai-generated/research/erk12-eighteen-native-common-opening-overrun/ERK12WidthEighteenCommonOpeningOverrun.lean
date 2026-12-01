module
public import ERK12WidthEighteenCommonClockOpening
public import ERK12WidthEighteenCommonOrdinaryRead
public import ERK12NativeCommonTieNormalization
public import ERK12NativeCommonPrimitiveNumeratorDegree
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The ordinary numerator hull cannot spend more than the
entire degree-six output budget while a particular common
clock still has its genuine opening ahead. Pay that clock's
localized cardinal at its actual first row; the overrun forces
zero output numerator, contradicted by the true open tie. -/
theorem actual_common_unseen_before_ordinary_overrun_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut hist : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α γ : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M)
    (common : ∀ x : K,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (debt : q.natDegree+J.card≤r)
    (γJ : γ∈J) (γ0 : γ≠0)
    (freeHead : blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) γ hist.val)
    (B : Finset K)
    (ordinary : ∀ x∈B,x∉J ∧ x∈sharpCoprimeNumeratorEvents A b w Q hist)
    (over : r+5<B.card+J.card) : False := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  obtain ⟨root,qpole⟩ := (common γ).mp γJ
  obtain ⟨p,pd,comp⟩ := common_cardinal_head_companion Q qpole qd
  obtain ⟨i,o,oc,jump,_,oldOne,oldHead,loud,z,tie,transverse⟩ :=
    actual_common_clock_has_transverse_first_opening strict ho f6 allRaw Ret cutData spill
      late line pure head core rel root qd qpole pd comp
  have older : hist.val ≤ i.val := by
    by_contra farther
    have after : o.val≤hist.val := by omega
    exact loud (blockMatch_of_earlier_prefix after freeHead)
  have le : i≤o := by change i.val ≤ o.val; omega
  have atCommon := blockMatch_add_read (blockMatch_smul_read ((cardinalInput γ).eval γ) oldOne)
    (blockMatch_smul_read (p.eval γ) oldHead)
  obtain ⟨R,Rd,reads⟩ := actual_common_cardinal_paid_read strict ho f6 allRaw le
    (by omega) (late.mono oc) line pure head core rel root pd comp atCommon
  have rd : R.natDegree≤r := by
    by_cases rz : R=0
    · simp [rz]
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt rz).mpr Rd)
  obtain ⟨G,Gd,Jrep⟩ := primitive_factor_of_anchored_quintic (cardinalInput γ)
    (cardinal_input_degree γ) (cardinal_input_anchored γ)
  let N := commonNormalizedNumerator M J q G (-R)
  have nD : N.natDegree+J.card≤r+5 := common_primitive_numerator_degree M J five sub q G R debt Gd rd
  have zeros (x : K) (xb : x∈B) : N.eval x=0 := by
    obtain ⟨outside,atEarlier⟩ := ordinary x xb
    have seen : x∈sharpCoprimeNumeratorEvents A b w Q o :=
      clock_block_event_set_mono c U (sharpCoprimeNumeratorEventData Q w)
        (show hist.val ≤ o.val from by omega) atEarlier
    have mixed : blockMatch c (evalNodes A (X*G)+weightedEval c w (-R)) U x o.val := by
      apply (blockMatch_read_congr ?_).mpr (reads x)
      intro k _ atX
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
        evalNodes_apply,weightedEval_apply,eval_neg,←Jrep]
      change (primitive (cardinalInput γ)).eval (c k)+(-R.eval (c k))*w k=
        (primitive (cardinalInput γ)).eval x-R.eval x*w k
      change c k=x at atX
      rw [atX]
      ring
    exact (actual_deflated_normalized_numerator_ordinary_read core (late.mono oc) rel
      M J common q G (-R) ds qs outside).mp mixed seen
  have zeroN : N=0 := by
    apply equal_poly_of_natDegree_lt_finite_grid B (by omega) (by rw [natDegree_zero]; omega)
    intro x hx
    rw [zeros x hx,eval_zero]
  have d0 : (originalDeflatedD M J).eval γ≠0 :=
    (original_deflated_D_eval_ne_iff M J γ).mpr
      (fun h=>(Finset.mem_sdiff.mp h).2 γJ)
  have pivot := common_tie_normalized_pivot_ne_zero M J Q q (finiteClockFactors J) p
    root γ0 d0 ds qs comp tie loud transverse
  have outLocal := reads γ
  rw [Jrep,sub_eq_add_neg,←neg_smul,←eval_neg] at outLocal
  have paid := (common_tie_scalar_of_normalized_numerator M J q G (-R) γ0 d0 pivot tie loud).mp outLocal
  change ((X:K[X])*G).eval γ=(γ/(q.eval γ-γ*(originalDeflatedD M J).eval γ*z))*N.eval γ at paid
  rw [zeroN,eval_zero,mul_zero,←Jrep] at paid
  exact cardinal_input_primitive_nonzero γ γ root root paid

#print axioms actual_common_unseen_before_ordinary_overrun_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
