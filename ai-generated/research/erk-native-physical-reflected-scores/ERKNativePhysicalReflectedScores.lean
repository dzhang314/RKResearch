module

public import RKCert.ReviewedNative.ReverseClockGain
public import RKEffectivePhysicalPools
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Native signed score floor directly on original physical pools -/
namespace RKResearch.Certified.Graded

open RKResearch Reverse RKCert.Endpoint
open scoped Matrix BigOperators Classical

noncomputable section
variable {K : Type*} [Field K] {s p : ℕ}

private def physicalPoolRow (c : Fin s→K) (a : K) : (Fin s→K) →ₗ[K] K :=
  row (fun i=>if c i=a then (1:K) else 0)

private theorem physical_pool_row_apply (c v : Fin s→K) (a : K) :
    physicalPoolRow c a v=physicalClockPool c v a := by
  simp only [physicalPoolRow,row_apply,physicalClockPool,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : c i=a <;> simp [same]

private def zeroPhysicalPoolSpace (c : Fin s→K) : Submodule K (Fin s→K) :=
  ⨅ a : K,(physicalPoolRow c a).ker

private theorem mem_zero_physical_pool_space {c v : Fin s→K} :
    v∈zeroPhysicalPoolSpace c ↔ ∀ a,physicalClockPool c v a=0 := by
  simp only [zeroPhysicalPoolSpace,Submodule.mem_iInf,LinearMap.mem_ker,physical_pool_row_apply]

private theorem physical_masked_pool (c v : Fin s→K) (a x : K) :
    physicalClockPool c (blockMask c a v) x=
      if a=x then physicalClockPool c v x else 0 := by
  by_cases same : a=x
  · subst a
    simp only [ite_self,physicalClockPool]
    apply Finset.sum_congr rfl
    intro i _
    by_cases cix : c i=x <;> simp [blockMask,cix]
  · rw [ite_eq_right same]
    unfold physicalClockPool
    apply Finset.sum_eq_zero
    intro i _
    by_cases cix : c i=x <;> simp [blockMask,cix,Ne.symm same]

private theorem physical_pool_space_masks (c : Fin s→K) :
    MaskInvariant c (zeroPhysicalPoolSpace c) := by
  intro a v hv
  apply mem_zero_physical_pool_space.mpr
  intro x
  rw [physical_masked_pool,mem_zero_physical_pool_space.mp hv x,ite_self]

private theorem physical_pool_space_mass (c : Fin s→K) (v : Fin s→K)
    (hv : v∈zeroPhysicalPoolSpace c) : (∑ i,v i)=0 := by
  have h := physical_clock_pool_moment c v (physicalWeightedClocks c v) le_rfl 0
  simp only [pow_zero,mul_one] at h
  rw [←h]
  exact Finset.sum_eq_zero (fun a _=>mem_zero_physical_pool_space.mp hv a)

private theorem actual_full_block_match_iff_physical_pool_zero (c v : Fin s→K) (a : K) :
    blockMatch c v (zeroPhysicalPoolSpace c) a s ↔ physicalClockPool c v a=0 := by
  constructor
  · rintro ⟨z,hz,read⟩
    have e : physicalClockPool c v a=physicalClockPool c z a := by
      unfold physicalClockPool
      apply Finset.sum_congr rfl
      intro i _
      by_cases same : c i=a <;> simp [same,read i i.isLt]
    rw [e]
    exact mem_zero_physical_pool_space.mp hz a
  · intro zero
    refine ⟨blockMask c a v,mem_zero_physical_pool_space.mpr ?_,fun i _ atA=>by simp [blockMask,atA]⟩
    intro x
    rw [physical_masked_pool]
    by_cases eq : a=x
    · subst x
      simp [zero]
    · rw [ite_eq_right eq]

/-- Actual rooted order p detects at least floor(p/2) distinct
nonzero reflected labels with nonzero aggregate original score.
This counts physical weighted fibres without assuming sign or
using an independent order of a reversed tableau. -/
theorem native_nonzero_reflected_physical_score_floor
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (ho : HasOrder p A b) :
    p/2≤((scoredPhysicalClocks (reflectedClock A) b).erase (0:K)).card := by
  let c := reflectedClock A
  have paid := reverse_failed_clock_blocks (r:=p/2) ho (zeroPhysicalPoolSpace c)
    (physical_pool_space_masks c) (physical_pool_space_mass c) (by omega)
  have same : failedNodes c b (zeroPhysicalPoolSpace c) s=(scoredPhysicalClocks c b).erase 0 := by
    ext a
    rw [mem_failedNodes,actual_full_block_match_iff_physical_pool_zero,Finset.mem_erase,
      mem_scored_physical_clocks]
  rwa [same] at paid

#print axioms native_nonzero_reflected_physical_score_floor

end
end RKResearch.Certified.Graded
end
