module
public import ERK12WidthEighteenCommonMixedMaskIff
public import ERK12NativeAnchoredQuinticModelEquality

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Exact input payment for an anchored quintic with a prescribed
bounded numerator. A truly unbegun common scalar is unrestricted,
whereas every other fixed model read is checked against the exact
calibrated physical numerator shape. -/
theorem actual_common_mixed_mask_realize_anchored_input
    {cut : Fin 18} {η w g : Fin 18→K} (late : LateAt cut.val η)
    {α : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M) (m0 : ∀ a∈M,a≠0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0)
    {r : ℕ} (r1 : 1≤r) (qdeg : q.natDegree+J.card≤r)
    (f N : K[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0) (nd : N.natDegree+J.card≤r+4)
    (zeros : ∀ a∈clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
      (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) cut.val,N.eval a=0)
    (reads : ∀ a∈M,a∉J \ clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
      (commonOpeningFeature J w) cut.val → f.eval a=sharpCommonNumeratorWeight M J q z a*N.eval a) :
    ∃ p : K[X],p.degree<(r:WithBot ℕ) ∧
      ∀ a : K,blockMatch (nodes A) (evalNodes A f+weightedEval (nodes A) w p)
        (sharpRawAnchoredBalanced A b) a cut.val := by
  obtain ⟨F,p,Fd,pD,deflated,atJ⟩ := common_normalized_numerator_surjective M J five sub
    (fun x hx=>m0 x (sub hx)) q ordinaryGuard r1 qdeg N nd (fun x=>f.eval x)
  have pdeg : p.degree<(r:WithBot ℕ) := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show p.natDegree<r by omega))
  have eq : ((X:K[X])*F)=f := by
    apply anchored_quintics_equal_of_five_model_reads M five m0
      (natDegree_mul_le_of_le (natDegree_X_le (R:=K)) Fd) fd
      (by rw [eval_mul,eval_X,zero_mul]) f0
    intro a am
    by_cases aj : a∈J
    · exact atJ a aj
    · have outside : a∈M \ J := Finset.mem_sdiff.mpr ⟨am,aj⟩
      have note : a∉J \ clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
          (commonOpeningFeature J w) cut.val := fun h=>aj (Finset.mem_sdiff.mp h).1
      rw [common_ordinary_model_scalar_eq M J q F p z outside (ordinaryGuard a outside),
        ←deflated,reads a am note]
  refine ⟨p,pdeg,?_⟩
  rw [←eq]
  apply (actual_common_mixed_mask_iff_normalized_hull_and_fixed_reads (F:=F) (p:=p)
    late core rel M J sub m0 common ds qs ordinaryGuard ties pivot).mpr
  constructor
  · rw [←deflated]
    exact zeros
  · intro a am no
    rw [eq,←deflated]
    exact reads a am no

#print axioms actual_common_mixed_mask_realize_anchored_input
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
