module
public import SDIRKSevenSimpleGhostSound

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- In the singular front-Kappa-zero chart the third-from-last weight
is earned and the unnormalized rear near edge is nonzero. This is
not a claim about the remaining rear A scalar spectral fibres. -/
theorem actual_kappa_zero_rear_live_arithmetic_of_replays
    (e : SimpleGhostReplays) (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (k : arithmeticKappa (frontFirstGap γ A)=0) :
    b 5≠0 ∧ RearArithmeticPhase γ A b := by
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  let z := γ⁻¹
  have hf (x : A 2 1≠0) : frontNearTap γ A≠0 := div_ne_zero x hγ
  have w : b 5≠0 := by
    intro g
    have phase := actual_terminal_ghost_phase ho ha hd hγ g
    have c : simpleRearRelation true v := phase.cubic
    by_cases j : A 2 1=0
    · have p := actual_terminal_ghost_contacts ho ha hd hγ g false j
      exact no_simple_ghost_contact e.zg (by decide) k c p.nn (p.pivot_free (inv_ne_zero hγ))
    · have p := actual_terminal_ghost_contacts ho ha hd hγ g true (hf j)
      exact no_simple_ghost_contact e.ag (by decide) k c p.nn (p.pivot_free (inv_ne_zero hγ))
  have h : A 6 5≠0 := by
    intro r
    by_cases j : A 2 1=0
    · exact no_actual_ZZ ho ha hd hγ j r
    · have pp := actual_causal_QP ho ha hd hγ true false (hf j) r
      change causalQ z (causalPhaseCoeffs u true) (causalPhaseCoeffs v false)=0 ∧
        causalP z (causalPhaseCoeffs u true) (causalPhaseCoeffs v false)=0 at pp
      rw [Z_causal_coeffs] at pp
      exact no_simple_ghost_contact (v:=(0:K)) e.az (by decide) k rfl pp.1 pp.2
  have b6 := (terminal_chronology ho ha hd hγ).2.1
  have hr : rearNearTap γ A b≠0 := div_ne_zero (mul_ne_zero h b6) (mul_ne_zero hγ w)
  exact ⟨w,(actual_rear_phase ho ha hd hγ w).resolve_left (fun v=>hr v.tapZero)⟩

#print axioms actual_kappa_zero_rear_live_arithmetic_of_replays
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
