module

public import RKFiniteSignedClockPools
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # True signed score support after physical fibres cancel -/
namespace RKResearch.Certified.Graded

open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

def scoredPhysicalClocks (c w : Fin s→K) : Finset K :=
  (physicalWeightedClocks c w).filter (fun a=>physicalClockPool c w a≠0)

theorem mem_scored_physical_clocks {c w : Fin s→K} {a : K} :
    a∈scoredPhysicalClocks c w ↔ physicalClockPool c w a≠0 := by
  rw [scoredPhysicalClocks,Finset.mem_filter]
  exact ⟨And.right,fun h=>⟨by
    by_contra off
    exact h (physical_clock_pool_off off),h⟩⟩

theorem scored_physical_clock_moment (c w : Fin s→K) (k : ℕ) :
    (∑ a∈scoredPhysicalClocks c w,physicalClockPool c w a*a^k)=
      ∑ i : Fin s,w i*c i^k := by
  rw [←physical_clock_pool_moment c w (physicalWeightedClocks c w) le_rfl]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ absent
  have h : physicalClockPool c w a=0 := by
    by_contra live
    exact absent (mem_scored_physical_clocks.mpr live)
  rw [h,zero_mul]

theorem all_signed_physical_pools_zero_of_small_score_support (c w : Fin s→K) (r : ℕ)
    (cap : (scoredPhysicalClocks c w).card≤r)
    (zeros : ∀ k<r,(∑ i : Fin s,w i*c i^k)=0) :
    ∀ a,physicalClockPool c w a=0 := by
  intro a
  by_contra live
  have h := finite_clock_moments_detect_pool (scoredPhysicalClocks c w)
    (physicalClockPool c w) r cap
    (fun k hk=>by rw [scored_physical_clock_moment]; exact zeros k hk) a
    (mem_scored_physical_clocks.mpr live)
  exact live h

/-- The ordinary count applies to genuinely nonzero signed pools,
not to the number of numerical labels carrying an individual read. -/
theorem all_signed_physical_pools_zero_of_nodal_hull (c w : Fin s→K)
    {P : K[X]} (nz : P≠0) (r : ℕ) (degree : P.natDegree≤r)
    (roots : ∀ a,physicalClockPool c w a≠0 → P.eval a=0)
    (zeros : ∀ k<r,(∑ i : Fin s,w i*c i^k)=0) :
    ∀ a,physicalClockPool c w a=0 := by
  have cap : (scoredPhysicalClocks c w).card≤r := by
    by_contra! more
    apply nz
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (scoredPhysicalClocks c w)
    · rw [degree_eq_natDegree nz]
      exact_mod_cast degree.trans_lt more
    · exact fun a ha=>roots a (mem_scored_physical_clocks.mp ha)
  exact all_signed_physical_pools_zero_of_small_score_support c w r cap zeros

#print axioms scored_physical_clock_moment
#print axioms all_signed_physical_pools_zero_of_nodal_hull

end
end RKResearch.Certified.Graded
end
