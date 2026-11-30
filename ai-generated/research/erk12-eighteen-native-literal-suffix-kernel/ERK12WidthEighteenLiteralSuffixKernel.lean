module
public import ERK12WidthEighteenLiteralPaidPools
public import ERK12WidthEighteenJointFibreKernel
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- An individual physical signed pool as a linear row. -/
def clockPoolForm {s : ℕ} (b c : Fin s→K) (z : K) : (Fin s→K)→ₗ[K] K := by
  classical
  exact row (fun i=>if c i=z then b i else 0)

theorem clockPoolForm_apply {s : ℕ} (b c v : Fin s→K) (z : K) :
    clockPoolForm b c z v=clockCharge b c v z := by
  classical
  simp only [clockPoolForm,clockCharge,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : c i=z <;> simp [clockPart,same]

theorem clockCharge_diag {s : ℕ} (b c v : Fin s→K) (z : K) :
    clockCharge b c (diag c v) z=z*clockCharge b c v z := by
  classical
  simp only [clockCharge,row_apply,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : c i=z
  · simp [clockPart,same,diag_apply,mul_assoc,mul_comm,mul_left_comm]
  · simp [clockPart,same]

/-- Literal last-six raw h-pool kernel, before any deletion,
reassignment, or identification of physical coordinates. -/
def sharpSuffixKernel (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    Submodule K (Fin 18→K) :=
  (prefixRestrict (by decide : 12≤18)).ker ⊓
    (ghostSpace b ⊓ ⨅ z : K,(clockPoolForm (quadraticSeed A b) (reflectedClock A) z).ker)

private theorem prefix_twelve_zero_iff_late (v : Fin 18→K) :
    prefixRestrict (by decide : 12≤18) v=0 ↔ LateAt 12 v := by
  constructor
  · intro h i early
    let j : Fin 12 := ⟨i.val,early⟩
    have eq : Fin.castLE (by decide : 12≤18) j=i := Fin.ext rfl
    have read := congrFun h j
    simpa only [prefixRestrict_apply,eq,Pi.zero_apply] using read
  · intro h
    ext j
    exact h (Fin.castLE (by decide : 12≤18) j) j.isLt

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem mem_sharpSuffixKernel {v : Fin 18→K} :
    v∈sharpSuffixKernel A b ↔ LateAt 12 v ∧ v∈ghostSpace b ∧
      ∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) v z=0 := by
  simp only [sharpSuffixKernel,Submodule.mem_inf,LinearMap.mem_ker,Submodule.mem_iInf,
    clockPoolForm_apply,prefix_twelve_zero_iff_late]

theorem sharpSuffixKernel_reflected_invariant :
    (sharpSuffixKernel A b).map (diag (reflectedClock A))≤sharpSuffixKernel A b := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨late,raw,pool⟩ := mem_sharpSuffixKernel.mp hv
  apply mem_sharpSuffixKernel.mpr
  refine ⟨late.diag _,mem_ghostSpace.mpr (fun i=>?_),fun z=>?_⟩
  · rw [diag_apply,mul_left_comm,mem_ghostSpace.mp raw i,mul_zero]
  · rw [clockCharge_diag,pool z,mul_zero]

theorem sharpSuffixKernel_clock_invariant :
    (sharpSuffixKernel A b).map (diag (nodes A))≤sharpSuffixKernel A b := by
  rintro _ ⟨v,hv,rfl⟩
  have eq : diag (nodes A) v=v-diag (reflectedClock A) v := by
    ext i
    simp [reflectedClock,diag_apply,sub_mul]
  rw [eq]
  exact (sharpSuffixKernel A b).sub_mem hv
    (sharpSuffixKernel_reflected_invariant (Submodule.mem_map_of_mem hv))

variable [CharZero K]

theorem actual_sharp_literal_suffix_kernel_pure
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) :
    sharpSuffixKernel A b≤zeroSpace A 6 := by
  intro v hv
  obtain ⟨late,raw,pool⟩ := mem_sharpSuffixKernel.mp hv
  apply (actual_sharp_anchored_H6_iff_h_marks ha ho f6 raw).mpr
  refine ⟨late 0 (by decide),fun k=>?_⟩
  rw [sharp_h_mark_eq_clockMoment,allPoolMoment_grouped]
  exact Finset.sum_eq_zero fun z _=>by rw [pool z,zero_mul]

/-- The physical A-advance is stable whenever both local pool tests
certify raw output. This bridge does not assert ordinary order of a
quotient. -/
theorem actual_sharp_literal_suffix_kernel_A_of_pool_guard
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (raw : ∀ w : Fin 18→K,
      (∀ z,clockCharge b (reflectedClock A) w z=0) →
      (∀ z,clockCharge (quadraticSeed A b) (reflectedClock A) w z=0) →
      w∈ghostSpace b) :
    (sharpSuffixKernel A b).map (mat A)≤sharpSuffixKernel A b := by
  rintro _ ⟨v,hv,rfl⟩
  have late := (mem_sharpSuffixKernel.mp hv).1
  obtain ⟨_,bm,hm⟩ := actual_sharp_literal_paid_successor_pools ha ho f6
    (actual_sharp_literal_suffix_kernel_pure ha ho f6 hv) late
  exact mem_sharpSuffixKernel.mpr
    ⟨(late.mat ha).mono (by decide),raw _ bm hm,hm⟩

/-- All-distinct living clocks give literal suffix stability without
assuming the projected pure spread. -/
theorem actual_sharp_literal_suffix_kernel_distinct
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (dist : LiveClockInjective A b) :
    (sharpSuffixKernel A b).map (mat A)≤sharpSuffixKernel A b ∧
      (sharpSuffixKernel A b).map (diag (nodes A))≤sharpSuffixKernel A b :=
  ⟨actual_sharp_literal_suffix_kernel_A_of_pool_guard ha ho f6
    (fun _ bp _=>actual_distinct_living_pool_kernel dist bp),sharpSuffixKernel_clock_invariant⟩

/-- Original sharp no-spill local kernel, including repeated living
clocks and raw silent peers. The two-by-two determinant uses exactly
the earned original-fibre guards. -/
theorem actual_sharp_literal_suffix_kernel_noSpill
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (no : NoLivingSpill A b) :
    (sharpSuffixKernel A b).map (mat A)≤sharpSuffixKernel A b ∧
      (sharpSuffixKernel A b).map (diag (nodes A))≤sharpSuffixKernel A b :=
  ⟨actual_sharp_literal_suffix_kernel_A_of_pool_guard ha ho f6
    (fun _ bp hp=>actual_noSpill_joint_pool_kernel ha ho f6 no bp hp),sharpSuffixKernel_clock_invariant⟩

#print axioms mem_sharpSuffixKernel
#print axioms actual_sharp_literal_suffix_kernel_pure
#print axioms actual_sharp_literal_suffix_kernel_distinct
#print axioms actual_sharp_literal_suffix_kernel_noSpill

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
