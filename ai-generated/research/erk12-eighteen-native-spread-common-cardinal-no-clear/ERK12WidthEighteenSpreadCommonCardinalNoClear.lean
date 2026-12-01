module
public import ERK12WidthEighteenSpreadCommonCardinalDebit
public import ERK12WidthEighteenSpreadCommonCardinalPayment
public import ERK12NativeCommonPrimitiveNumeratorDegree
public import ERKNativeRootBudgetSum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A true common cardinal cannot vanish throughout the actual
measured prefix if at least one of the five fixed model clocks is
not common. This replaces the all-raw-specific early living fixed
read by the original local rank sum and an exact polynomial debit. -/
theorem actual_spread_common_cardinal_not_clearable
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (Ccut : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut → i∈Ret.kept)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18 → K} {α γ : K} {Q p q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    (M J : Finset K) (five : M.card=5) (sub : J⊆M)
    (model : ∀ a : K,a∈M ↔ originalLobattoClockD a=0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q)
    (qCap : q.natDegree+J.card≤r) (guard : ∀ a∈M \ J,q.eval a≠0)
    (leftOver : J.card<5) :
    ¬blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ cut.val := by
  intro clear
  obtain ⟨R,Rd,read⟩ := actual_spread_common_cardinal_paid_read strict ho f6
    (le_refl cut) (Nat.le_succ cut.val) late line pure head core rel root pd deflated clear
  have rd : R.natDegree≤r := by
    by_cases zero : R=0
    · simp [zero]
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt zero).mpr Rd)
  obtain ⟨G,gd,jRep⟩ := primitive_factor_of_anchored_quintic (cardinalInput γ)
    (cardinal_input_degree γ) (cardinal_input_anchored γ)
  let N := commonNormalizedNumerator M J q G (-R)
  have cap : N.natDegree+J.card≤r+5 := common_primitive_numerator_degree M J five sub q G R qCap gd rd
  have nz : N≠0 := by
    intro zero
    have leftCard : 0<(M \ J).card := by rw [Finset.card_sdiff_of_subset sub,five]; omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp leftCard
    have aRoot : originalLobattoClockD a=0 := (model a).mp (Finset.mem_sdiff.mp ha).1
    have d0 : (originalDeflatedD M J).eval a=0 := by
      by_contra nz
      exact ((original_deflated_D_eval_ne_iff M J a).mp nz) ha
    have g0 : G.eval a≠0 := by
      intro z
      apply cardinal_input_primitive_nonzero γ a root aRoot
      rw [jRep,eval_mul,z,mul_zero]
    have e : N.eval a=0 := by rw [zero,eval_zero]
    change (commonNormalizedNumerator M J q G (-R)).eval a=0 at e
    rw [commonNormalizedNumerator,eval_add,eval_mul,eval_mul,d0,zero_mul,add_zero] at e
    exact mul_ne_zero (guard a ha) g0 e
  let d := sharpLocalNoncoreDebit A b cut
  have upper := finite_observation_root_capacity (fun x : ClockSite (nodes A)=>(x:K))
    Subtype.val_injective d J N nz le_rfl
    (fun x=>actual_spread_common_primitive_local_debit ho cut late line head core rel root
      M J common ds qs jRep read x)
  have total := sharp_local_noncore_debit_total strict ho f6 cut
  change (∑ x : ClockSite (nodes A),d x)=cut.val-
    finrank K ((sharpRawAnchoredBalanced A b).map (restrictStageColumns (Finset.Iio cut))) at total
  have lower := sharp_original_prefix_noncore_budget Ret Ccut keepEarly rank
  rw [total] at upper
  change (6+r)+finrank K ((sharpRawAnchoredBalanced A b).map
    (restrictStageColumns (Finset.Iio cut))) ≤ cut.val-1 at lower
  omega

#print axioms actual_spread_common_cardinal_not_clearable

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
