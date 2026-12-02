module

public import ERK12WidthEighteenCyclicRankTwoSmallJacobiExits
public import ERK12WidthEighteenCyclicRankTwoQuarticDormantExit

@[expose] public section

/-! # Both degrees exclude a real quiet-living original origin at head length two -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

theorem CyclicActualHeadFrame.real_rank_two_quiet_living_origin_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b 2 U w) (living : b 0≠0) (quiet : firstSeed A b 0=0) :
    False := by
  obtain ⟨R,H,T⟩ := M.rank_two_paid_quartic strict ho f6 nonaligned noEigen escape
  let D := originalCyclicDormantClocks A b
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  have x0 : (0:ℝ)∈D := Finset.mem_image.mpr
    ⟨0,(mem_originalCyclicDormantSites 0).mpr ⟨living,quiet⟩,c0⟩
  have three := M.rank_two_dormant_clocks_three strict ho f6 nonaligned noEigen escape
    (Or.inl living)
  have dvd : (X:ℝ[X])∣R*nodalHull D := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,nodalHull_eval_of_mem x0,mul_zero]
  have low := T.dormant_degree_at_least_three ho three dvd
  have high := T.degree
  rcases (show R.natDegree=3 ∨ R.natDegree=4 by omega) with r3|r4
  · exact M.real_rank_two_quiet_living_cubic_false strict ho f6 nonaligned noEigen escape living quiet T r3
  · exact M.rank_two_quiet_living_quartic_false strict ho f6 nonaligned noEigen escape living quiet T r4

#print axioms CyclicActualHeadFrame.real_rank_two_quiet_living_origin_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
