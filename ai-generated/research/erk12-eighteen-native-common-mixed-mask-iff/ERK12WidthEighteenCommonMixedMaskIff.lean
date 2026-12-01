module
public import ERK12WidthEighteenCommonOrdinaryRead
public import ERK12NativeCommonTieNormalization
public import ERKNativeCommonTwoEventClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Fixed scalar weight when the common clock has actually
opened. Before its opening this coefficient does not constrain
that site's genuine free scalar read. -/
def sharpCommonNumeratorWeight (M J : Finset K) (q : K[X]) (z : K→K) (x : K) : K :=
  if x∈J then x/(q.eval x-x*(originalDeflatedD M J).eval x*z x) else x/q.eval x

/-- Independent unlocked scalar identity on a fixed noncommon
clock. The cleared D0 read is exactly zero there. -/
theorem common_ordinary_model_scalar_eq
    (M J : Finset K) (q F p : K[X]) (z : K→K) {a : K}
    (outside : a∈M \ J) (q0 : q.eval a≠0) :
    ((X:K[X])*F).eval a=sharpCommonNumeratorWeight M J q z a*
      (commonNormalizedNumerator M J q F p).eval a := by
  have aj := (Finset.mem_sdiff.mp outside).2
  have da : (originalDeflatedD M J).eval a=0 := by
    simp only [originalDeflatedD,eval_mul,eval_C,finite_clock_factors_eval_zero _ outside,mul_zero]
  simp only [sharpCommonNumeratorWeight,ite_eq_right aj,commonNormalizedNumerator,
    eval_add,eval_mul,eval_X,da,zero_mul,add_zero]
  field_simp [q0] <;> ring

/-- Exact original block condition for a mixed anchored input
at any measured prefix. The residual hull tests the deflated
numerator. The scalar read at each non-free fixed model is
its calibrated weight times that same numerator. At an unbegun
common root, neither physical feature is tested.

This is a local matching equivalence, not yet an assertion
that a prescribed normalized polynomial can be physically paid
at an arbitrary rank/degree. -/
theorem actual_common_mixed_mask_iff_normalized_hull_and_fixed_reads
    {cut : Fin 18} {η w g : Fin 18→K} (late : LateAt cut.val η)
    {α : K} {Q q F p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (M J : Finset K) (sub : J⊆M) (m0 : ∀ a∈M,a≠0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w) cut.val
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) cut.val
    let N := commonNormalizedNumerator M J q F p
    (∀ a : K,blockMatch c (evalNodes A ((X:K[X])*F)+weightedEval c w p) U a cut.val) ↔
      (∀ a∈B,N.eval a=0) ∧
      ∀ a∈M,a∉J \ O → ((X:K[X])*F).eval a=sharpCommonNumeratorWeight M J q z a*N.eval a := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w) cut.val
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) cut.val
  let N := commonNormalizedNumerator M J q F p
  let f := (X:K[X])*F
  let mixed := evalNodes A f+weightedEval c w p
  let v (x : K) := f.eval x • (1:Fin 18→K)+p.eval x • w
  let ζ := sharpCommonNumeratorWeight M J q z
  have loc (x : K) : blockMatch c mixed U x cut.val ↔ blockMatch c (v x) U x cut.val := by
    apply blockMatch_read_congr
    intro i _ read
    simp only [mixed,v,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
      evalNodes_apply,weightedEval_apply]
    change f.eval (c i)+p.eval (c i)*w i=f.eval x+p.eval x*w i
    change c i=x at read
    rw [read]
  have d0 (x : K) (xj : x∈J) : (originalDeflatedD M J).eval x≠0 :=
    (original_deflated_D_eval_ne_iff M J x).mpr (fun h=>(Finset.mem_sdiff.mp h).2 xj)
  have noncommon (x : K) (xj : x∉J) :
      blockMatch c mixed U x cut.val ↔ (x∈B → N.eval x=0) := by
    have eq : x∈B ↔ x∈sharpCoprimeNumeratorEvents A b w Q cut :=
      (mem_ordinary_residual_event xj).trans mem_clock_block_event_set.symm
    rw [eq]
    exact actual_deflated_normalized_numerator_ordinary_read core late rel M J common q F p ds qs xj
  have hit (x : K) (xo : x∈O) : ¬blockMatch c w U x cut.val := (mem_common_opening_event.mp xo).2
  have quiet (x : K) (xj : x∈J) (xo : x∉O) : blockMatch c w U x cut.val :=
    not_not.mp (fun no=>xo (mem_common_opening_event.mpr ⟨xj,no⟩))
  have line (x : K) (xj : x∈J) (xo : x∈O) (xb : x∉B) :
      blockMatch c (v x) U x cut.val ↔ f.eval x=ζ x*N.eval x := by
    have t : blockMatch c (1-z x • w) U x cut.val :=
      not_not.mp (fun broken=>xb ((mem_common_residual_event xj).mpr broken))
    change blockMatch c (v x) U x cut.val ↔ f.eval x=sharpCommonNumeratorWeight M J q z x*N.eval x
    rw [sharpCommonNumeratorWeight,ite_eq_left xj]
    exact common_tie_scalar_of_normalized_numerator M J q F p (m0 x (sub xj)) (d0 x xj)
      (pivot x xj) t (hit x xo)
  have normalFixed (x : K) (xm : x∈M) (xj : x∉J) : f.eval x=ζ x*N.eval x :=
    common_ordinary_model_scalar_eq M J q F p z (Finset.mem_sdiff.mpr ⟨xm,xj⟩)
      (ordinaryGuard x (Finset.mem_sdiff.mpr ⟨xm,xj⟩))
  have completed (x : K) (xj : x∈J) (xb : x∈B) :
      blockMatch c (v x) U x cut.val → f.eval x=0 ∧ p.eval x=0 :=
    common_residual_loud_forces_independent_reads ties xj xb _ _
  have unpack (x : K) (xj : x∈J) (f0 : f.eval x=0) :
      N.eval x=0 ↔ p.eval x=0 := by
    have xx := m0 x (sub xj)
    have e := f0
    change ((X:K[X])*F).eval x=0 at e
    rw [eval_mul,eval_X] at e
    have F0 := (mul_eq_zero.mp e).resolve_left xx
    simp only [N,commonNormalizedNumerator,eval_add,eval_mul,F0,mul_zero,zero_add]
    exact ⟨fun h=>(mul_eq_zero.mp h).resolve_left (d0 x xj),fun h=>by rw [h,mul_zero]⟩
  change (∀ a : K,blockMatch c mixed U a cut.val) ↔
    (∀ a∈B,N.eval a=0) ∧ ∀ a∈M,a∉J \ O → f.eval a=ζ a*N.eval a
  constructor
  · intro all
    have zeros (a : K) (ab : a∈B) : N.eval a=0 := by
      by_cases aj : a∈J
      · obtain ⟨ff,pp⟩ := completed a aj ab ((loc a).mp (all a))
        exact (unpack a aj ff).mpr pp
      · exact (noncommon a aj).mp (all a) ab
    refine ⟨zeros,fun a am no=>?_⟩
    by_cases aj : a∈J
    · have ao : a∈O := not_not.mp (fun absent=>no (Finset.mem_sdiff.mpr ⟨aj,absent⟩))
      by_cases ab : a∈B
      · have z0 := (completed a aj ab ((loc a).mp (all a))).1
        rw [z0,zeros a ab,mul_zero]
      · exact (line a aj ao ab).mp ((loc a).mp (all a))
    · exact normalFixed a am aj
  · rintro ⟨zeros,reads⟩ a
    by_cases aj : a∈J
    · apply (loc a).mpr
      by_cases ao : a∈O
      · have no : a∉J \ O := fun h=>(Finset.mem_sdiff.mp h).2 ao
        have fRead := reads a (sub aj) no
        by_cases ab : a∈B
        · have f0 : f.eval a=0 := by rwa [zeros a ab,mul_zero] at fRead
          have p0 := (unpack a aj f0).mp (zeros a ab)
          change blockMatch c (f.eval a • (1:Fin 18→K)+p.eval a • w) U a cut.val
          rw [f0,p0,zero_smul,zero_smul,zero_add]
          exact blockMatch_zero_read
        · exact (line a aj ao ab).mpr fRead
      · have h := quiet a aj ao
        have scalar := common_head_clear_implies_scalar_clear ties aj h
        exact blockMatch_add_read (blockMatch_smul_read (f.eval a) scalar)
          (blockMatch_smul_read (p.eval a) h)
    · exact (noncommon a aj).mpr (zeros a)

#print axioms actual_common_mixed_mask_iff_normalized_hull_and_fixed_reads
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
