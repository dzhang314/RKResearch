module
public import ERK12WidthEighteenReverseBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]

private theorem back_zero_of_first_seed {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} (first : firstSeed A b=0) :
    back A b 0=⊥ := by
  change K∙firstSeed A b=⊥
  rw [first,Submodule.span_zero_singleton]

private theorem back_one_of_first_seed {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} (first : firstSeed A b=0) :
    back A b 1=K∙quadraticSeed A b := by
  change back A b 0 ⊔ (back A b 0).map (mat A.transpose) ⊔
    (back A b 0).map (diag (reflectedClock A)) ⊔ (K∙quadraticSeed A b)=_
  rw [back_zero_of_first_seed first]
  simp

private theorem actual_back_unit_clock_step {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} (n : ℕ)
    (cap : finrank K (back A b (n+1))≤finrank K (back A b n)+1)
    (escape : ¬ (back A b n).map (diag (reflectedClock A))≤back A b n) :
    back A b (n+1)=back A b n ⊔ (back A b n).map (diag (reflectedClock A)) := by
  let U := back A b n
  let US := U ⊔ U.map (diag (reflectedClock A))
  have inc : US≤back A b (n+1) :=
    sup_le (adjointFlag_le_succ _ _) (adjointFlag_clock _ _)
  have lt : U<US := lt_of_le_of_ne le_sup_left
    (fun e=>escape ((show U.map (diag (reflectedClock A))≤US from le_sup_right).trans e.ge))
  have add := Submodule.finrank_lt_finrank_of_lt lt
  change back A b (n+1)=US
  exact (Submodule.eq_of_le_of_finrank_le inc (by
    change finrank K (back A b (n+1))≤finrank K US
    change finrank K (back A b (n+1))≤finrank K U+1 at cap
    omega)).symm

variable [CharZero K]

/-- With four measured rank-one reverse steps, the actual quadratic
seed generates the complete reflected polynomial band. The fourth
flag is not assumed equal to an entire numerical annihilator. -/
theorem actual_paid_reverse_unit_ranks_form_h_band {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder p A b)
    (order : 10≤p) (first : firstSeed A b=0)
    (exactRanks : ∀ n≤4,finrank K (back A b n)=n ∧ back A b n=primitiveBack A b n) :
    (∀ n≤4,back A b n=weightedBand (reflectedClock A) (quadraticSeed A b) n) ∧
      ∀ n : ℕ,1≤n → n≤3 →
        ¬ (back A b n).map (diag (reflectedClock A))≤back A b n := by
  let T := diag (reflectedClock A)
  let h := quadraticSeed A b
  have primRank (n : ℕ) (hn : n≤4) : finrank K (primitiveBack A b n)=n := by
    rw [←(exactRanks n hn).2]
    exact (exactRanks n hn).1
  have largerEscape (n : ℕ) (lo : 2≤n) (hi : n≤3) :
      ¬ (back A b n).map T≤back A b n := by
    rw [(exactRanks n (by omega)).2]
    intro stable
    have g := reverse_clock_invariant_gain strict ho n (by omega) stable
    rw [primRank n (by omega),primRank (n+1) (by omega)] at g
    omega
  have residual (n : ℕ) (pos : 1≤n) (hi : n≤4) :
      UnitQuadratic.normalizedResidual A b n∈back A b n := by
    rw [(exactRanks n hi).2]
    have r := adjointFlag_credit (A:=A) (b:=b) (monomialCredit A b) (n-1)
      (monomial_mem_credit (A:=A) (b:=b) (n-1) n (by omega))
    rw [show n-1+1=n by omega] at r
    exact (primitiveBack A b n).smul_mem _ r
  have firstEscape : ¬ (back A b 1).map T≤back A b 1 :=
    UnitQuadratic.localized_native_reverse_impossible strict ho order first
      (fun n hn=>(exactRanks n hn).1)
      (largerEscape 2 (by decide) (by decide)) (largerEscape 3 (by decide) (by decide))
      (residual 2 (by decide) (by decide)) (residual 3 (by decide) (by decide))
  have allEscape (n : ℕ) (lo : 1≤n) (hi : n≤3) :
      ¬ (back A b n).map T≤back A b n := by
    by_cases e : n=1
    · simpa only [e] using firstEscape
    · exact largerEscape n (by omega) hi
  have filled (n : ℕ) (hn : n≤4) : back A b n=chain T ⊥ h n := by
    induction n with
    | zero => exact back_zero_of_first_seed first
    | succ n ih =>
      by_cases one : n=0
      · subst n
        rw [back_one_of_first_seed first]
        simp [chain,h]
      · have cap : finrank K (back A b (n+1))≤finrank K (back A b n)+1 := by
          rw [(exactRanks (n+1) hn).1,(exactRanks n (by omega)).1]
        rw [actual_back_unit_clock_step n cap (allEscape n (by omega) (by omega)),ih (by omega)]
        exact clock_chain_next (T:=T) (U:=⊥) (w:=h) (by simp) (by omega)
  exact ⟨fun n hn=>(filled n hn).trans (weightedBand_eq_actual_clock_chain _ _ _).symm,
    allEscape⟩

#print axioms actual_paid_reverse_unit_ranks_form_h_band

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
