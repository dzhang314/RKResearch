module
public import ERK12WidthEighteenMinimumNormalizedOrdinaryRows

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- On a common root, the actual fresh opening ties the fixed scalar
to the calibrated numerator; the actual later living read also puts
that label in the numerator hull. The absent common axis is free. -/
theorem actual_minimum_normalized_common_block (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0)
    (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (F p : ℝ[X]) {n : ℕ} (room : n≤12) {a : ℝ} (aj : a∈P.shared) :
    blockMatch (nodes A) (evalNodes A ((X:ℝ[X])*F)+weightedEval (nodes A) w p) U a n ↔
      (a∈minimumLiteralResidualLabels M P.shared n → (minimumNormalizedNumerator P F p).eval a=0) ∧
      (a∈minimumLiteralOpeningLabels M P.shared n →
        ((X:ℝ[X])*F).eval a=minimumCommonCalibratedWeight P a*(minimumNormalizedNumerator P F p).eval a) := by
  obtain ⟨T⟩ := P.ties a aj
  let c := nodes A
  let f := (X:ℝ[X])*F
  let N := minimumNormalizedNumerator P F p
  let O := minimumLiteralOpeningLabels M P.shared n
  let B := minimumLiteralResidualLabels M P.shared n
  let candidate := f.eval a•(1:Fin 18→ℝ)+p.eval a•w
  have read : blockMatch c (evalNodes A f+weightedEval c w p) U a n ↔
      blockMatch c candidate U a n := by
    apply blockMatch_read_congr
    intro i _ own
    simp only [candidate,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
      evalNodes_apply,weightedEval_apply]
    change f.eval (c i)+p.eval (c i)*w i=f.eval a+p.eval a*w i
    rw [own]
  have a0 : a≠0 := ne_of_gt (P.interior a (P.sharedSubset aj)).1
  have d0 : (originalDeflatedD P.grid P.shared).eval a≠0 :=
    (original_deflated_D_eval_ne_iff P.grid P.shared a).mpr (fun h=>(Finset.mem_sdiff.mp h).2 aj)
  have seen := minimum_literal_common_event_tests aj T room
  have shape : blockMatch c candidate U a n ↔
      (T.row.val<n → f.eval a+p.eval a*w T.row=0) ∧
      (∀ j∈minimumEightPrefixRows M,j.val<n → T.row < j → c j=a → f.eval a=0) :=
    actual_minimum_common_fibre_two_literal_reads strict last prot M a0 T.exterior T.own
      T.first (fun j jR after own=>(T.later j jR after own).2) (f.eval a) (p.eval a) room
  change blockMatch c (evalNodes A f+weightedEval c w p) U a n ↔
    (a∈B → N.eval a=0) ∧ (a∈O → f.eval a=minimumCommonCalibratedWeight P a*N.eval a)
  rw [read]
  have head : a∈O → ¬blockMatch c w U a n := seen.1.mp
  have misses : a∈B → a∈O := by
    intro residual
    obtain ⟨j,_,early,late,_⟩ := (minimum_literal_common_residual_at aj T).mp residual
    exact (minimum_literal_common_opening_at aj T).mpr
      ((show T.row.val < j.val from late).trans early)
  have unpack (anchored : f.eval a=0) : N.eval a=0 ↔ p.eval a=0 := by
    have eq := anchored
    change ((X:ℝ[X])*F).eval a=0 at eq
    rw [eval_mul,eval_X] at eq
    have F0 := (mul_eq_zero.mp eq).resolve_left a0
    simp only [N,minimumNormalizedNumerator,commonNormalizedNumerator,eval_add,eval_mul,
      F0,mul_zero,zero_add]
    exact ⟨fun h=>(mul_eq_zero.mp h).resolve_left d0,fun h=>by rw [h,mul_zero]⟩
  by_cases residual : a∈B
  · have opening := misses residual
    obtain ⟨j,jR,early,late,own⟩ := (minimum_literal_common_residual_at aj T).mp residual
    have tEarly := (minimum_literal_common_opening_at aj T).mp opening
    constructor
    · intro matched
      obtain ⟨before,after⟩ := shape.mp matched
      have f0 := after j jR early late own
      have q := before tEarly
      rw [f0,zero_add] at q
      have p0 := (mul_eq_zero.mp q).resolve_right T.loud
      have N0 := (unpack f0).mpr p0
      exact ⟨fun _=>N0,fun _=>by rw [f0,N0,mul_zero]⟩
    · rintro ⟨van,forced⟩
      have N0 := van residual
      have f0 := forced opening
      rw [N0,mul_zero] at f0
      have p0 := (unpack f0).mp N0
      apply shape.mpr
      exact ⟨fun _=>by rw [f0,p0,zero_mul,add_zero],fun _ _ _ _ _=>f0⟩
  · by_cases opening : a∈O
    · have saved : blockMatch c (1-P.z a•w) U a n :=
        not_not.mp (fun fail=>residual (seen.2.mpr fail))
      have line : blockMatch c candidate U a n ↔
          f.eval a=minimumCommonCalibratedWeight P a*N.eval a := by
        rw [minimumCommonCalibratedWeight,ite_eq_left aj]
        exact common_tie_scalar_of_normalized_numerator P.grid P.shared P.q F p a0 d0
          (P.pivot a aj) saved (head opening)
      rw [line]
      exact ⟨fun eq=>⟨fun no=>(residual no).elim,fun _=>eq⟩,fun h=>h.2 opening⟩
    · have quiet := Nat.le_of_not_gt (fun early=>opening ((minimum_literal_common_opening_at aj T).mpr early))
      have const := blockMatch_of_earlier_prefix quiet T.scalarFirst
      have h := (T.headMatches n room).mpr quiet
      have all : blockMatch c candidate U a n :=
        blockMatch_add_read (blockMatch_smul_read (f.eval a) const) (blockMatch_smul_read (p.eval a) h)
      exact ⟨fun _=>⟨fun no=>(residual no).elim,fun yes=>(opening yes).elim⟩,fun _=>all⟩

#print axioms actual_minimum_normalized_common_block

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
