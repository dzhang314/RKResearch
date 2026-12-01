module
public import ERK12WidthEighteenNonzeroQLocalRead
public import ERK12NativeCommonNormalizedNumerator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem actual_local_numerator_read_when_not_common
    {cut : Fin 18} {g w η : Fin 18 → K} {α : K} {Q : K[X]}
    (core : g ∈ sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (a : K) (noc : a≠0 → originalLobattoClockD a=0 → Q.eval a≠0)
    (f p num : K[X]) (f0 : f.eval 0=0)
    (norm : Q.eval a*f.eval a+(a*originalLobattoClockD a)*p.eval a=a*num.eval a)
    (atOrigin : a=0 → Q.eval 0=0 → num.eval 0=originalLobattoClockD 0*p.eval 0) :
    blockMatch (nodes A) (evalNodes A f+weightedEval (nodes A) w p)
      (sharpRawAnchoredBalanced A b) a cut.val ↔
      (a ∈ sharpCoprimeNumeratorEvents A b w Q cut → num.eval a=0) := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let F := f.eval a • (1:Fin 18 → K)+p.eval a • w
  have hmatch : blockMatch c (evalNodes A f+weightedEval c w p) U a cut.val ↔
      blockMatch c F U a cut.val :=
    blockMatch_read_congr (fun i _ h=>by
      simp only [F,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
        evalNodes_apply,weightedEval_apply]
      change f.eval (c i)+p.eval (c i)*w i=f.eval a+p.eval a*w i
      rw [h])
  have event : a ∈ sharpCoprimeNumeratorEvents A b w Q cut ↔
      ¬blockMatch c (sharpCoprimeNumeratorEventData Q w a) U a cut.val :=
    mem_clock_block_event_set
  rw [hmatch,event]
  have paid := actual_delayed_original_block_relation core late rel a
  by_cases qz : Q.eval a=0
  · rw [sharpCoprimeNumeratorEventData,ite_eq_left qz]
    have scalar : blockMatch c F U a cut.val ↔ p.eval a=0 ∨ blockMatch c w U a cut.val := by
      by_cases az : a=0
      · subst a
        rw [show F=p.eval 0 • w by simp [F,f0]]
        exact blockMatch_scaled_read_iff_zero_or_match
      · have nz : a*originalLobattoClockD a ≠ 0 :=
          mul_ne_zero az (fun dz=>noc az dz qz)
        rw [qz,zero_smul,sub_zero] at paid
        exact blockMatch_two_read_at_clear_constant ((blockMatch_nonzero_smul_read nz).mp paid)
    have coeff : p.eval a=0 ↔ num.eval a=0 := by
      by_cases az : a=0
      · subst a
        have d0 : originalLobattoClockD (0:K)≠0 := by norm_num [originalLobattoClockD]
        rw [atOrigin rfl qz]
        exact ⟨fun e=>by rw [e,mul_zero],fun e=>(mul_eq_zero.mp e).resolve_left d0⟩
      · have e := norm
        rw [qz,zero_mul,zero_add,mul_assoc] at e
        have v := mul_left_cancel₀ az e
        have d0 : originalLobattoClockD a≠0 := fun dz=>noc az dz qz
        rw [←v]
        exact ⟨fun e=>by rw [e,mul_zero],fun e=>(mul_eq_zero.mp e).resolve_left d0⟩
    rw [scalar,coeff]
    constructor
    · rintro (zero|hidden) h
      · exact zero
      · exact (h hidden).elim
    · intro h
      by_cases hidden : blockMatch c w U a cut.val
      · exact Or.inr hidden
      · exact Or.inl (h hidden)
  · rw [sharpCoprimeNumeratorEventData,ite_eq_right qz]
    by_cases az : a=0
    · subst a
      rw [ite_eq_left rfl]
      have hide : blockMatch c F U 0 cut.val := by
        apply (blockMatch_two_read_eliminate_head qz paid).mpr
        left
        rw [f0,mul_zero,zero_mul,zero_mul,add_zero]
      exact ⟨fun _ h=>(h blockMatch_zero_read).elim,fun _=>hide⟩
    · rw [ite_eq_right az,blockMatch_two_read_eliminate_head qz paid,norm]
      constructor
      · rintro (zero|hide) visible
        · exact (mul_eq_zero.mp zero).resolve_left az
        · exact (visible hide).elim
      · intro h
        by_cases hide : blockMatch c 1 U a cut.val
        · exact Or.inr hide
        · exact Or.inl (by rw [h hide,mul_zero])

/-- The same actual ordinary numerator condition applies away from
the true shared set when common roots are present elsewhere. The
removed factor T is canceled only at this noncommon numeric label.
The two exceptional readings at numeric zero remain literal. -/
theorem actual_deflated_normalized_numerator_ordinary_read
    {cut : Fin 18} {g w η : Fin 18→K} {α : K} {Q : K[X]}
    (core : g∈sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (M J : Finset K) (common : ∀ x : K,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (q F p : K[X])
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q)
    {a : K} (apart : a∉J) :
    blockMatch (nodes A) (evalNodes A (X*F)+weightedEval (nodes A) w p)
      (sharpRawAnchoredBalanced A b) a cut.val ↔
      (a∈sharpCoprimeNumeratorEvents A b w Q cut →
        (commonNormalizedNumerator M J q F p).eval a=0) := by
  let T := finiteClockFactors J
  let N := commonNormalizedNumerator M J q F p
  let f := (X:K[X])*F
  have f0 : f.eval 0=0 := by simp only [f,eval_mul,eval_X,zero_mul]
  have norm : Q.eval a*f.eval a+(a*originalLobattoClockD a)*p.eval a=a*(T*N).eval a := by
    have eq := common_normalized_numerator_cleared M J T originalLobattoPolynomial Q q F p ds qs a
    rw [original_lobatto_poly_eval] at eq
    change Q.eval a*f.eval a+(a*originalLobattoClockD a)*p.eval a=T.eval a*a*N.eval a at eq
    rw [eq,eval_mul]
    ring
  have origin (az : a=0) (pole : Q.eval 0=0) :
      (T*N).eval 0=originalLobattoClockD 0*p.eval 0 := by
    have t0 : T.eval 0≠0 := finite_clock_factors_eval_nonzero J (az ▸ apart)
    have q0 : q.eval 0=0 := by
      rw [qs,eval_mul] at pole
      exact (mul_eq_zero.mp pole).resolve_left t0
    have d := congrArg (fun P : K[X]=>P.eval (0:K)) ds
    change (originalLobattoPolynomial (K:=K)).eval 0=(T*originalDeflatedD M J).eval 0 at d
    rw [original_lobatto_poly_eval,eval_mul] at d
    rw [d]
    simp only [N,commonNormalizedNumerator,eval_mul,eval_add,q0,zero_mul,zero_add]
    ring
  rw [actual_local_numerator_read_when_not_common core late rel a
    (fun _ dz qz=>apart ((common a).mpr ⟨dz,qz⟩)) f p (T*N) f0 norm origin]
  rw [eval_mul]
  have tn : T.eval a≠0 := finite_clock_factors_eval_nonzero J apart
  constructor
  · intro h m
    exact (mul_eq_zero.mp (h m)).resolve_left tn
  · intro h m
    rw [h m,mul_zero]

#print axioms actual_deflated_normalized_numerator_ordinary_read
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
