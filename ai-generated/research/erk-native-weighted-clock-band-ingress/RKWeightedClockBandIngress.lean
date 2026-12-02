module

public import RKCert.ReviewedNative.WeightedClockBand
public import RKCert.ReviewedNative.GradedColumns
public import RKFiniteSignedClockPools

@[expose] public section

/-! # An exact weighted polynomial band earned from its actual clock marks -/
namespace RKResearch.Certified.Graded

open RKCert.Endpoint RKCert.Endpoint.WeightedClock Polynomial Module
open scoped BigOperators Classical

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

theorem physical_weighted_clocks_eq_weighted_sites (c h : Fin s→K) :
    physicalWeightedClocks c h=weightedSites c h := by
  ext a
  rw [mem_physical_weighted_clocks,mem_weightedSites]
  exact exists_congr (fun _=>and_comm)

theorem weighted_band_le_of_actual_marks (c h : Fin s→K)
    (V : Submodule K (Fin s→K)) (n : ℕ)
    (paid : ∀ k<n,(diag c^k) h∈V) :
    weightedBand c h n≤V := by
  intro v hv
  obtain ⟨P,pd,rfl⟩ := mem_weightedBand.mp hv
  by_cases p0 : P=0
  · rw [p0,map_zero]
    exact V.zero_mem
  have nd : P.natDegree<n := (natDegree_lt_iff_degree_lt p0).mpr pd
  rw [P.as_sum_range' n nd,map_sum]
  apply V.sum_mem
  intro k hk
  have e : weightedEval c h (monomial k (P.coeff k))=
      P.coeff k • (diag c^k) h := by
    funext i
    rw [weightedEval_apply,eval_monomial,diag,LinearMap.pow_mulLeft]
    change P.coeff k*c i^k*h i=P.coeff k*(c i^k*h i)
    exact mul_assoc _ _ _
  rw [e]
  exact V.smul_mem _ (paid k (Finset.mem_range.mp hk))

theorem weighted_band_eq_of_clock_marks_and_rank (c h : Fin s→K)
    (V : Submodule K (Fin s→K)) (n : ℕ)
    (paid : ∀ k<n,(diag c^k) h∈V)
    (enough : n≤(physicalWeightedClocks c h).card)
    (cap : finrank K V≤n) : weightedBand c h n=V := by
  apply Submodule.eq_of_le_of_finrank_le (weighted_band_le_of_actual_marks c h V n paid)
  rw [weightedBand_rank c h n (by rwa [physical_weighted_clocks_eq_weighted_sites] at enough)]
  exact cap

theorem clock_map_invariant_of_exact_weighted_band (c h : Fin s→K) (n : ℕ)
    (full : (physicalWeightedClocks c h).card≤n) :
    (weightedBand c h n).map (diag c)≤weightedBand c h n := by
  rw [weightedBand_eq_range c h n (by rwa [physical_weighted_clocks_eq_weighted_sites] at full)]
  rintro _ ⟨v,hv,rfl⟩
  exact weighted_range_clock c h hv

#print axioms weighted_band_eq_of_clock_marks_and_rank
#print axioms clock_map_invariant_of_exact_weighted_band

end
end RKResearch.Certified.Graded
end
