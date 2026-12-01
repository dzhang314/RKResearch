module
public import ERK12WidthEighteenQZeroAffineContact
public import ERK12WidthEighteenQZeroSpreadNoMissing

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem degree_lt_two_le_one (P : K[X]) (h : P.degree < ↑(2:ℕ)) :
    P.degree ≤ 1 := by
  by_cases e : P=0
  · simp [e]
  · have m : P.natDegree < 2 := (natDegree_lt_iff_degree_lt e).mpr h
    have n : P.natDegree ≤ (1:ℕ) := Nat.lt_succ_iff.mp m
    exact degree_le_of_natDegree_le n

/-- True rank-one Q=0 late-line chart, after the measured original
prefix has been proved to see all five model constants. This exit
requires neither endpoint marks nor a classification of their
physical placement. It does not use ordinary order after folds. -/
theorem actual_qzero_spread_rank_one_affine_after_all_five_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K ∙ η)
    {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (five : M.card=5) (roots : ∀ x∈M,originalLobattoClockD x=0)
    (visible : ∀ x∈M,¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x cut.val) :
    False := by
  let G := sharpRawAnchoredBalanced A b
  obtain ⟨i,early,a,f,different,aM,fM,freeA,freeF,_,fourOpen⟩ :=
    actual_penultimate_constant_detection M (nodes A) 1 G cut (by omega) visible
  let n : Fin 18 := ⟨i.val+1,(Nat.succ_le_of_lt early).trans_lt cut.isLt⟩
  have bound : n ≤ cut := Nat.succ_le_of_lt early
  have step : n.val ≤ i.val+1 := le_rfl
  have aRoot := roots a aM
  have fRoot := roots f fM
  obtain ⟨v,vG,P,Pd,aTrace⟩ := actual_qzero_spread_free_cardinal_next_step (r:=1) strict ho f6
    (le_of_lt early) bound step late line head core Qzero aRoot freeA
  obtain ⟨u,uG,Q,Qd,fTrace⟩ := actual_qzero_spread_free_cardinal_next_step (r:=1) strict ho f6
    (le_of_lt early) bound step late line head core Qzero fRoot freeF
  let T := M.erase f
  have four : 4≤T.card := by
    change 4 ≤ (M.erase f).card
    rw [Finset.card_erase_of_mem fM,five]
  have tRoots (x : K) (hx : x∈T) : originalLobattoClockD x=0 ∧ x≠f := by
    obtain ⟨ne,xM⟩ := Finset.mem_erase.mp hx
    exact ⟨roots x xM,ne⟩
  have tes (x : K) (hx : x∈T) :
      P.eval x*(primitive (cardinalInput f)).eval x=
        Q.eval x*(primitive (cardinalInput a)).eval x := by
    obtain ⟨ne,xM⟩ := Finset.mem_erase.mp hx
    exact actual_paid_cardinal_contact_cross n x a f vG uG P Q aTrace fTrace (fourOpen x xM ne)
  obtain ⟨pZero,_⟩ := actual_cardinal_primitives_forbid_nonzero_affine_pair
    different aRoot fRoot T four tRoots P Q (degree_lt_two_le_one P Pd) (degree_lt_two_le_one Q Qd) tes
  let J := (primitive (cardinalInput a)).eval a
  have jNZ : J≠0 := cardinal_input_primitive_nonzero a a aRoot aRoot
  apply fourOpen a aM different
  refine ⟨J⁻¹ • v,G.smul_mem _ vG,fun i ht ha=>?_⟩
  have known := aTrace i ht
  rw [ha,pZero,eval_zero,zero_mul,add_zero] at known
  simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,←known]
  change J⁻¹*J=1
  exact inv_mul_cancel₀ jNZ

/-- An actual real sharp late-line chart with moving length one
and at least ten true living weights cannot have zero delayed
numerator. This includes every visible length-one case once the
separately certified late line and exact head are selected. -/
theorem actual_real_qzero_spread_rank_one_false
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Ret.kept) (fewRaw : (physicalZeroSites b).card≤8)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ ℝ∙η)
    {w : Fin 18 → ℝ}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+1=5)
    {g : Fin 18 → ℝ} {α : ℝ} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) : False := by
  obtain ⟨M,five,model,seen⟩ := actual_real_qzero_spread_all_five_constants (r:=1)
    strict ho f6 Ret C keepEarly fewRaw late line head rank core Qzero
  exact actual_qzero_spread_rank_one_affine_after_all_five_false strict ho f6 cut late line
    head core Qzero M five (fun x hx=>(model x).mp hx) seen

#print axioms actual_qzero_spread_rank_one_affine_after_all_five_false
#print axioms actual_real_qzero_spread_rank_one_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
