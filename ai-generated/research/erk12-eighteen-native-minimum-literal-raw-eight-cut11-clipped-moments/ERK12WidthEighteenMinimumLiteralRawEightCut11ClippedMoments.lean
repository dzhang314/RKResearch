module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11RayBand

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b v : Fin 18→K}

/-- Original physical profile whose value is P at each nonunit
allowed clock, and zero on every internal raw row and at the
unit terminal. This is a column, not a tableau compression. -/
def rawEightOffUnitProfile (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    K[X] →ₗ[K] (Fin 18→K) := by
  classical
  exact ∑ x∈originalOffUnitSignedScores A b,
    (Polynomial.leval x).smulRight (originalAllowedBlockColumn A b x)

/-- Three exact linear moments of the original step-three ray
against six entire allowed off-unit blocks. -/
def rawEightOffUnitMoment (A : Matrix (Fin 18) (Fin 18) K)
    (b v : Fin 18→K) (k : ℕ) : K[X] →ₗ[K] K := by
  classical
  exact ∑ x∈originalOffUnitSignedScores A b,
    (originalAllowedBlockMass A b x v*(1-x)^k) • Polynomial.leval x

theorem raw_eight_offunit_profile_apply (P : K[X]) :
    rawEightOffUnitProfile A b P=
      ∑ x∈originalOffUnitSignedScores A b,P.eval x • originalAllowedBlockColumn A b x := by
  simp only [rawEightOffUnitProfile,LinearMap.sum_apply,LinearMap.smulRight_apply,Polynomial.leval_apply]

theorem raw_eight_offunit_moment_apply (k : ℕ) (P : K[X]) :
    rawEightOffUnitMoment A b v k P=
      ∑ x∈originalOffUnitSignedScores A b,(originalAllowedBlockMass A b x v*(1-x)^k)*P.eval x := by
  simp only [rawEightOffUnitMoment,LinearMap.sum_apply,LinearMap.smul_apply,Polynomial.leval_apply,smul_eq_mul]

private theorem raw_eight_clip_pair (w : Fin 18→K) (P : K[X]) :
    row w (rawEightOffUnitProfile A b P)=
       ∑ x∈originalOffUnitSignedScores A b,P.eval x*originalAllowedBlockMass A b x w := by
  rw [raw_eight_offunit_profile_apply,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,smul_eq_mul,←original_allowed_block_mass_paired_column]

private theorem raw_eight_clip_clock_mass (x : K) (w : Fin 18→K) :
    originalAllowedBlockMass A b x (diag (reflectedClock A) w)=
    (1-x)*originalAllowedBlockMass A b x w := by
  unfold originalAllowedBlockMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change ((1:K)-nodes A i)*w i=(1-x)*w i
  rw [(mem_originalAllowedClockPool.mp hi).2]

theorem actual_raw_eight_offunit_profile_at_allowed
    (strict : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    (P : K[X]) (i : Fin 18) (allowed : i=0 ∨ b i≠0) :
    rawEightOffUnitProfile A b P i=if i=t then 0 else P.eval (nodes A i) := by
  classical
  rw [raw_eight_offunit_profile_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases term : i=t
  · rw [ite_eq_left term]
    apply Finset.sum_eq_zero
    intro x hx
    have notIn : i∉originalAllowedClockPool A b x := by
      intro m
      have c := (mem_originalAllowedClockPool.mp m).2
      rw [term,actual_last_active_E6_axis_is_unit strict ho last axis] at c
      exact one_not_original_offunit_signed_scores (c.symm ▸ hx)
    rw [originalAllowedBlockColumn,ite_eq_right notIn,mul_zero]
  · rw [ite_eq_right term]
    have present : nodes A i∈originalOffUnitSignedScores A b := by
      have g := (actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).2
      apply (g _).mpr
      rcases allowed with zero|live
      · apply Or.inl
        subst i
        simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
      · obtain ⟨_,_,rest⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
        simpa only [originalLobattoClockD] using (rest i term live).2
    rw [Finset.sum_eq_single_of_mem (nodes A i) present]
    · rw [originalAllowedBlockColumn,
        ite_eq_left (mem_originalAllowedClockPool.mpr ⟨allowed,rfl⟩),mul_one]
    · intro x _ ne
      have no : i∉originalAllowedClockPool A b x := fun h=>ne (mem_originalAllowedClockPool.mp h).2.symm
      rw [originalAllowedBlockColumn,ite_eq_right no,mul_zero]

/-- Two original ray moments certify the whole physical profile
in E6. The third moment certifies it in E5 with only the
true last-active coordinate added. -/
theorem actual_raw_eight_offunit_profile_credits
    (strict : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b)
    (P : K[X]) (m0 : rawEightOffUnitMoment A b v 0 P=0)
    (m1 : rawEightOffUnitMoment A b v 1 P=0) :
    rawEightOffUnitProfile A b P∈treeSpace A 6 ∧
      (rawEightOffUnitMoment A b v 2 P=0 →
        rawEightOffUnitProfile A b P∈treeSpace A 5⊔(K ∙ coordinate (K:=K) t)) := by
  let χ := rawEightOffUnitProfile A b P
  let L := minimumLiteralAllowedDual A b
  let Y := diag (reflectedClock A)
  let U := LinearMap.ker (row χ)
  have symm (w : Fin 18→K) : row χ w=row w χ := by
    simpa only [row_apply] using dotProduct_comm χ w
  have ls : L.map Y≤L := actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have l0 : L≤U := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    rw [symm,show χ=rawEightOffUnitProfile A b P from rfl,raw_eight_clip_pair]
    apply Finset.sum_eq_zero
    intro x _
    rw [original_allowed_dual_block_mass_zero ls x hw,mul_zero]
  have paid (k : ℕ) (w : Fin 18→K)
      (eq : ∀ x : K,originalAllowedBlockMass A b x w=
        originalAllowedBlockMass A b x v*(1-x)^k) :
      row w χ=rawEightOffUnitMoment A b v k P := by
    rw [show χ=rawEightOffUnitProfile A b P from rfl,raw_eight_clip_pair,raw_eight_offunit_moment_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [eq x,mul_comm (P.eval x)]
  have v0 : v∈U := by
    apply LinearMap.mem_ker.mpr
    rw [symm]
    exact (paid 0 v (fun x=>by rw [pow_zero,mul_one])).trans m0
  have v1 : Y v∈U := by
    apply LinearMap.mem_ker.mpr
    rw [symm]
    have e (x : K) : originalAllowedBlockMass A b x (Y v)=
        originalAllowedBlockMass A b x v*(1-x)^1 := by
      change originalAllowedBlockMass A b x (diag (reflectedClock A) v)=_
      rw [raw_eight_clip_clock_mass,pow_one,mul_comm]
    exact (paid 1 (Y v) e).trans m1
  obtain ⟨_,band4,band5,_⟩ := actual_minimum_literal_raw_eight_cut11_ray_band strict ho f6 last axis raw eight
    vThree outside
  have layer4 : primitiveBack A b 4≤U := by
    change primitiveBack A b 4=(L⊔(K ∙ v))⊔(K ∙ Y v) at band4
    rw [band4]
    exact sup_le (sup_le l0 ((Submodule.span_singleton_le_iff_mem ..).mpr v0))
      ((Submodule.span_singleton_le_iff_mem ..).mpr v1)
  have w4 := actual_minimum_literal_raw_eight_primitive_four_annihilator strict ho f6 last axis raw eight
  refine ⟨?_,?_⟩
  · have quiet : χ∈annih (primitiveBack A b 4) :=
      mem_annih.mpr (fun w hw=>LinearMap.mem_ker.mp (layer4 hw))
    rw [w4,annih_annih] at quiet
    exact quiet
  · intro m2
    have v2 : Y (Y v)∈U := by
      apply LinearMap.mem_ker.mpr
      rw [symm]
      have e (x : K) : originalAllowedBlockMass A b x (Y (Y v))=
          originalAllowedBlockMass A b x v*(1-x)^2 := by
        change originalAllowedBlockMass A b x (diag (reflectedClock A) (diag (reflectedClock A) v))=_
        rw [raw_eight_clip_clock_mass,raw_eight_clip_clock_mass,pow_two]
        ac_rfl
      exact (paid 2 (Y (Y v)) e).trans m2
    have layer5 : primitiveBack A b 5≤U := by
      change primitiveBack A b 5=((L⊔(K ∙ v))⊔(K ∙ Y v))⊔(K ∙ Y (Y v)) at band5
      rw [band5,←band4]
      exact sup_le layer4 ((Submodule.span_singleton_le_iff_mem ..).mpr v2)
    have w5 := actual_minimum_literal_raw_eight_cut11_primitive_five_annihilator
      strict ho f6 last axis raw eight vThree outside
    have quiet : χ∈annih (primitiveBack A b 5) :=
      mem_annih.mpr (fun w hw=>LinearMap.mem_ker.mp (layer5 hw))
    rw [w5,annih_annih] at quiet
    exact quiet

#print axioms actual_raw_eight_offunit_profile_at_allowed
#print axioms actual_raw_eight_offunit_profile_credits

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
