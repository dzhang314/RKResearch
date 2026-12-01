module
public import ERK12WidthEighteenMinimumNormalizedFixedWeight
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- Real ordinary exterior rows read the normalized numerator,
including a genuinely non-origin numeric-zero row. Deflation
is canceled only off its known actual common-root set. -/
theorem minimum_normalized_ordinary_row_iff (P : MinimumCommonNormalizedModel M w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (F p : ℝ[X]) {i : Fin 18} (iR : i∈minimumEightPrefixRows M) {a : ℝ}
    (own : nodes A i=a) (apart : a∉P.shared) :
    ((X:ℝ[X])*F).eval a+p.eval a*w i=0 ↔ (minimumNormalizedNumerator P F p).eval a=0 := by
  let H := finiteClockFactors P.shared
  let D₀ := originalDeflatedD P.grid P.shared
  have Hn : H.eval a≠0 := finite_clock_factors_eval_nonzero P.shared apart
  have qRaw : Q.eval a=H.eval a*P.q.eval a := by
    simpa only [eval_mul] using congrArg (fun S : ℝ[X]=>S.eval a) P.Qsplit
  have dRaw : originalLobattoClockD a=H.eval a*D₀.eval a := by
    simpa only [original_lobatto_poly_eval,eval_mul] using congrArg (fun S : ℝ[X]=>S.eval a) P.Dsplit
  have data := flags.scalar i iR
  rw [own,qRaw,dRaw] at data
  have physical : a*D₀.eval a=P.q.eval a*w i := by
    apply mul_left_cancel₀ Hn
    linear_combination data
  by_cases az : a=0
  · have wi := zeroLoud i iR (own.trans az)
    have qv : P.q.eval a=0 := by
      apply (mul_eq_zero.mp (?_ : P.q.eval a*w i=0)).resolve_right wi
      rw [←physical,az,zero_mul]
    have d0 : D₀.eval a≠0 := (original_deflated_D_eval_ne_iff P.grid P.shared a).mpr (fun h=>
      (ne_of_gt (P.interior a (Finset.mem_sdiff.mp h).1).1) az)
    have f0 : ((X:ℝ[X])*F).eval a=0 := by simp only [eval_mul,eval_X,az,zero_mul]
    rw [f0,zero_add]
    change p.eval a*w i=0 ↔ (commonNormalizedNumerator P.grid P.shared P.q F p).eval a=0
    simp only [commonNormalizedNumerator,eval_add,eval_mul,qv,zero_mul,zero_add]
    change p.eval a*w i=0 ↔ D₀.eval a*p.eval a=0
    constructor
    · intro h
      rw [(mul_eq_zero.mp h).resolve_right wi,mul_zero]
    · intro h
      rw [(mul_eq_zero.mp h).resolve_left d0,zero_mul]
  · have qn : P.q.eval a≠0 := by
      intro van
      have dz : D₀.eval a=0 := by
        apply (mul_eq_zero.mp (?_ : a*D₀.eval a=0)).resolve_left az
        rw [physical,van,zero_mul]
      have r : originalLobattoClockD a=0 := by rw [dRaw,dz,mul_zero]
      have q : Q.eval a=0 := by rw [qRaw,van,mul_zero]
      exact apart ((P.sharedRoots a).mpr ⟨r,q⟩)
    have test :
        P.q.eval a*(((X:ℝ[X])*F).eval a+p.eval a*w i)=
          a*(minimumNormalizedNumerator P F p).eval a := by
      simp only [minimumNormalizedNumerator,commonNormalizedNumerator,eval_mul,eval_add,eval_X]
      change P.q.eval a*(a*F.eval a+p.eval a*w i)=a*(P.q.eval a*F.eval a+D₀.eval a*p.eval a)
      linear_combination -(p.eval a)*physical
    constructor
    · intro h
      rw [h,mul_zero] at test
      exact (mul_eq_zero.mp test.symm).resolve_left az
    · intro h
      rw [h,mul_zero] at test
      exact (mul_eq_zero.mp test).resolve_left qn

/-- On a noncommon block the exact set of ordinary residual events
places precisely the normalized numerator-zero condition. The literal
physical origin is anchored and pays no denominator. -/
theorem actual_minimum_normalized_ordinary_block (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0)
    (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (F p : ℝ[X]) {n : ℕ} (room : n≤12) {a : ℝ} (apart : a∉P.shared) :
    blockMatch (nodes A) (evalNodes A ((X:ℝ[X])*F)+weightedEval (nodes A) w p) U a n ↔
      (a∈minimumLiteralResidualLabels M P.shared n → (minimumNormalizedNumerator P F p).eval a=0) := by
  rw [actual_minimum_block_match_iff_exterior_zeros prot M _ a room,
    minimum_literal_ordinary_residual_at flags P.sharedRoots apart]
  constructor
  · intro matched seen
    obtain ⟨i,iR,early,own⟩ := seen
    have read := matched i early ((minimum_eight_prefix_rows_actual M).2 i iR).2.2 own
    simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply,own] at read
    exact (minimum_normalized_ordinary_row_iff P flags zeroLoud F p iR own apart).mp read
  · intro paid i early outside own
    simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply]
    by_cases i0 : i=0
    · subst i
      have c0 : nodes A (0:Fin 18)=0 := minimum_strict_origin_clock_zero strict
      have w0 : w 0=0 := origin_zeroSpace strict 4 w4
      simp only [c0,w0,eval_mul,eval_X,zero_mul,mul_zero,add_zero]
    · have iR := (minimum_eight_prefix_rows_iff last prot M i).mpr
        ⟨early.trans_le room,i0,outside⟩
      rw [own]
      exact (minimum_normalized_ordinary_row_iff P flags zeroLoud F p iR own apart).mpr
        (paid ⟨i,iR,early,own⟩)

#print axioms minimum_normalized_ordinary_row_iff
#print axioms actual_minimum_normalized_ordinary_block

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
