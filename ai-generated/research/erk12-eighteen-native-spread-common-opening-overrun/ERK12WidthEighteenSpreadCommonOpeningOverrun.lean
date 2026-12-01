module
public import ERK12WidthEighteenSpreadCommonFreeResidualForeign
public import ERK12WidthEighteenCommonOrdinaryRead
public import ERK12NativeCommonTieNormalization
public import ERK12NativeCommonPrimitiveNumeratorDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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
theorem actual_spread_common_unseen_before_ordinary_overrun_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut hist : Fin 18}
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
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
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (eventual : ∀ x∈J,x∈clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
      (commonOpeningFeature J w) cut.val)
    (pivot : ∀ x∈J,q.eval x-x*(originalDeflatedD M J).eval x*z x≠0)
    (γJ : γ∈J) (γ0 : γ≠0)
    (freeHead : blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) γ hist.val)
    (B : Finset K)
    (ordinary : ∀ x∈B,x∉J ∧ x∈sharpCoprimeNumeratorEvents A b w Q hist)
    (over : r+5<B.card+J.card) : False := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  obtain ⟨root,qpole⟩ := (common γ).mp γJ
  obtain ⟨p,pd,comp⟩ := common_cardinal_head_companion Q qpole qd
  obtain ⟨i,oldOne,oldHead,loudN,tieN⟩ := ties γ γJ
  have ic : i < cut := by
    by_contra notBefore
    exact (mem_common_opening_event.mp (eventual γ γJ)).2
      (blockMatch_of_earlier_prefix (le_of_not_gt notBefore) oldHead)
  let o : Fin 18 := ⟨i.val+1,(Nat.succ_le_of_lt ic).trans_lt cut.isLt⟩
  have jump : o.val=i.val+1 := rfl
  have oc : o≤cut := Nat.succ_le_of_lt ic
  have loud : ¬blockMatch c w U γ o.val := loudN
  have tie : blockMatch c (1-z γ • w) U γ o.val := tieN
  have older : hist.val ≤ i.val := by
    by_contra farther
    have after : o.val≤hist.val := by omega
    exact loud (blockMatch_of_earlier_prefix after freeHead)
  have le : i≤o := by change i.val ≤ o.val; omega
  have atCommon := blockMatch_add_read (blockMatch_smul_read ((cardinalInput γ).eval γ) oldOne)
    (blockMatch_smul_read (p.eval γ) oldHead)
  obtain ⟨R,Rd,reads⟩ := actual_spread_common_cardinal_paid_read strict ho f6 le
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
  have paidPivot := pivot γ γJ
  have outLocal := reads γ
  rw [Jrep,sub_eq_add_neg,←neg_smul,←eval_neg] at outLocal
  have paid := (common_tie_scalar_of_normalized_numerator M J q G (-R) γ0 d0 paidPivot tie loud).mp outLocal
  change ((X:K[X])*G).eval γ=(γ/(q.eval γ-γ*(originalDeflatedD M J).eval γ*z γ))*N.eval γ at paid
  rw [zeroN,eval_zero,mul_zero,←Jrep] at paid
  exact cardinal_input_primitive_nonzero γ γ root root paid

/-- A real remaining common physical opening prevents residual
degree overrun now. Every residual event is ordinary while a free
common exists, by the earlier literal no-missing fixed proof. -/
theorem actual_spread_common_free_residual_degree_capacity
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut hist : Fin 18} (prior : hist≤cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M)
    (common : ∀ x : K,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (debt : q.natDegree+J.card≤r)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (eventual : ∀ x∈J,x∈clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
      (commonOpeningFeature J w) cut.val)
    (pivot : ∀ x∈J,q.eval x-x*(originalDeflatedD M J).eval x*z x≠0) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w) hist.val
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) hist.val
    (J \ O).Nonempty → B.card+J.card≤r+5 := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w) hist.val
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) hist.val
  intro remaining
  obtain ⟨γ,read⟩ := remaining
  obtain ⟨inJ,notO⟩ := Finset.mem_sdiff.mp read
  have still : blockMatch c w U γ hist.val :=
    not_not.mp (fun fail=>notO (mem_common_opening_event.mpr ⟨inJ,fail⟩))
  have γ0 : γ≠0 := by
    have h := ((common γ).mp inJ).1
    intro zero
    rw [zero] at h
    norm_num [originalLobattoClockD] at h
  have foreign := actual_spread_common_free_residual_events_are_foreign strict ho f6
    (late.mono prior) line pure head core rel qd J common ties inJ still
  have ordinary (x : K) (xb : x∈B) : x∉J ∧ x∈sharpCoprimeNumeratorEvents A b w Q hist := by
    have off : x∉J := fun xj=>foreign x xb ((common x).mp xj).1
    exact ⟨off,mem_clock_block_event_set.mpr ((mem_ordinary_residual_event off).mp xb)⟩
  by_contra over
  change ¬(B.card+J.card≤r+5) at over
  exact actual_spread_common_unseen_before_ordinary_overrun_false strict ho f6
    late line pure head core rel qd M J five sub common ds qs debt ties eventual pivot inJ γ0 still B ordinary (by omega)

#print axioms actual_spread_common_unseen_before_ordinary_overrun_false
#print axioms actual_spread_common_free_residual_degree_capacity
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
