module
public import ERK12LatestClockProjectionKernel
public import ERK12WidthEighteenLiteralSuffixKernel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- All selected slots are actual raw stage positions in the last
six. A live terminal is never in this selected mask. -/
def sharpRawLateMask (b : Fin 18→K) : Finset (Fin 18) :=
  Finset.univ.filter (fun i=>(12:ℕ)≤(i:ℕ) ∧ b i=0)

theorem mem_sharpRawLateMask {i : Fin 18} :
    i∈sharpRawLateMask b ↔ (12:ℕ)≤(i:ℕ) ∧ b i=0 := by
  simp [sharpRawLateMask]

private theorem sharp_raw_late_mask_support (v : Fin 18→K) :
    (∀ i∉sharpRawLateMask b,v i=0) ↔ LateAt 12 v ∧ v∈ghostSpace b := by
  constructor
  · intro support
    constructor
    · intro i early
      apply support
      intro eligible
      exact (not_le_of_gt early) (mem_sharpRawLateMask.mp eligible).1
    · apply mem_ghostSpace.mpr
      intro i
      by_cases bi : b i=0
      · rw [bi,zero_mul]
      · have extinct : v i=0 := support i (fun inn=>bi (mem_sharpRawLateMask.mp inn).2)
        rw [extinct,mul_zero]
  · rintro ⟨late,raw⟩ i out
    by_cases early : (i:ℕ)<12
    · exact late i early
    · have bi : b i≠0 := fun z=>out (mem_sharpRawLateMask.mpr ⟨Nat.le_of_not_gt early,z⟩)
      exact (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi

abbrev sharpLatestProjection (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  latestClockProjection (sharpRawLateMask b) (reflectedClock A) (quadraticSeed A b)

theorem sharpLatestProjection_ker :
    (sharpLatestProjection A b).ker=sharpSuffixKernel A b := by
  ext v
  rw [LinearMap.mem_ker]
  change latestClockProjection (sharpRawLateMask b) (reflectedClock A)
    (quadraticSeed A b) v=0 ↔ v∈sharpSuffixKernel A b
  rw [latestClockProjection_zero_iff,sharp_raw_late_mask_support,mem_sharpSuffixKernel,and_assoc]

theorem sharpLatestProjection_living_weights_unchanged (v : Fin 18→K) :
    diag b (sharpLatestProjection A b v)=diag b v :=
  latestClockProjection_preserves_weight_product _ _ _ _ _
    (fun _ inS=>(mem_sharpRawLateMask.mp inS).2)

theorem sharpLatestProjection_h_pools_unchanged (v : Fin 18→K) (a : K) :
    clockCharge (quadraticSeed A b) (reflectedClock A) (sharpLatestProjection A b v) a=
      clockCharge (quadraticSeed A b) (reflectedClock A) v a :=
  latestClockProjection_preserves_full_pools _ _ _ _ _

variable [CharZero K]

/-- The physical projection kernel is genuinely A-invariant on the
actual sharp tableau in either independently checked branch. -/
theorem actual_sharp_latest_projection_stable
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (conditions : NoLivingSpill A b ∨ LiveClockInjective A b) :
    (sharpLatestProjection A b).ker.map (mat A)≤(sharpLatestProjection A b).ker := by
  rw [sharpLatestProjection_ker]
  rcases conditions with no | dist
  · exact (actual_sharp_literal_suffix_kernel_noSpill ha ho f6 no).1
  · exact (actual_sharp_literal_suffix_kernel_distinct ha ho f6 dist).1

#print axioms sharpLatestProjection_ker
#print axioms sharpLatestProjection_living_weights_unchanged
#print axioms sharpLatestProjection_h_pools_unchanged
#print axioms actual_sharp_latest_projection_stable

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
