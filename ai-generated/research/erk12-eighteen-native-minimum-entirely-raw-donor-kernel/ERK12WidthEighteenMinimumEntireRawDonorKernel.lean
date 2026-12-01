module
public import ERK12WidthEighteenMinimumEntireRawDonorRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Three actual A-reads on the original internal raw coordinate
space. This is a linear map of original columns, not a tableau. -/
def originalThreeLivingRawRead (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (ix : Fin 3→Fin 18) :
    ghostSpace (minimumInternalMaskWeights b)→ₗ[K] (Fin 3→K) :=
  (LinearMap.pi (fun q=>(LinearMap.proj (ix q)).comp (mat A))).comp
    (ghostSpace (minimumInternalMaskWeights b)).subtype

variable [CharZero K]

/-- The actual cleared primitive table is an onto certificate
for the original internal raw-to-three-living read map. -/
theorem actual_three_living_original_raw_read_surjective
    (strict : ∀ i j,i≤j → A i j=0) (raw : zeroSpace A 6≤ghostSpace b)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) :
    Function.Surjective (originalThreeLivingRawRead A b ix) := by
  classical
  let a := minimumInternalMaskWeights b
  let x := nodes A (ix 0)
  let y := nodes A (ix 1)
  let z := nodes A (ix 2)
  let M := earlyRawDonorMatrix x y z
  let P (k : Fin 3) : ghostSpace a :=
    ⟨diag (ghostIndicator a) (earlyRawDonorPayload A x y k),
      ghost_axis_mask_image_is_raw a _⟩
  have observed (q k : Fin 3) : originalThreeLivingRawRead A b ix (P k) q=M q k := by
    change mat A (diag (ghostIndicator (minimumInternalMaskWeights b))
      (earlyRawDonorPayload A x y k)) (ix q)=M q k
    rw [early_raw_donor_masked_column_paid strict raw (E.live q) x y
      (fun i before=>E.paidPrefix i (before.trans_le (E.beforeThird q))) k]
    fin_cases q <;> simp [M,earlyRawDonorMatrix,x,y,z]
  have d01 : x-y≠0 := sub_ne_zero.mpr (fun eq=> (by decide : (0:Fin 3)≠1) (E.separate eq))
  have d02 : x-z≠0 := sub_ne_zero.mpr (fun eq=> (by decide : (0:Fin 3)≠2) (E.separate eq))
  have d12 : y-z≠0 := sub_ne_zero.mpr (fun eq=> (by decide : (1:Fin 3)≠2) (E.separate eq))
  have det : M.det≠0 := by
    change (earlyRawDonorMatrix x y z).det≠0
    rw [early_raw_donor_det]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 (E.nonzero 0))) (pow_ne_zero 3 (E.nonzero 1)))
      (pow_ne_zero 2 (E.nonzero 2))) (pow_ne_zero 3 d01)) (pow_ne_zero 2 d02)) (pow_ne_zero 2 d12)
  have onto : Function.Surjective M.mulVec :=
    (Matrix.mulVec_surjective_iff_isUnit (A:=M)).mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr det))
  intro v
  obtain ⟨r,agree⟩ := onto v
  refine ⟨∑ k,r k • P k,?_⟩
  rw [map_sum]
  funext q
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,observed]
  simpa only [Matrix.mulVec,dotProduct,mul_comm] using congrFun agree q

/-- Exactly eight internal raw rows make the actual three-read
nullspace literally equal to the five pure quintic directions. -/
theorem actual_entirely_raw_eight_donor_kernel_exact
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) {ix : Fin 3→Fin 18}
    (E : EarlyThreeLivingDonorRows A b ix)
    (eight : ((physicalZeroSites b).erase 0).card=8) :
    LinearMap.ker (originalThreeLivingRawRead A b ix)=
      (zeroSpace A 5).comap (ghostSpace (minimumInternalMaskWeights b)).subtype := by
  let G := ghostSpace (minimumInternalMaskWeights b)
  let T := originalThreeLivingRawRead A b ix
  have onto := actual_three_living_original_raw_read_surjective strict raw E
  have rg : finrank K T.range=3 := by
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun]
  have inG : zeroSpace A 5≤G := by
    intro v hv
    have f6 := zeroSpace_mono A (by decide : 5≤6) hv
    have z : v∈zeroSpace A 6⊓ghostSpace b := Submodule.mem_inf.mpr ⟨f6,raw f6⟩
    rw [actual_anchored_raw_six_eq_internal_mask strict ho] at z
    exact (Submodule.mem_inf.mp z).1
  have inc : (zeroSpace A 5).comap G.subtype≤LinearMap.ker T := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    funext q
    change mat A (v:Fin 18→K) (ix q)=0
    have p : (v:Fin 18→K)∈zeroSpace A 5 := hv
    have aP := raw (mat_zeroSpace_charZero A 5 p)
    exact (mul_eq_zero.mp (mem_ghostSpace.mp aP (ix q))).resolve_left (E.live q)
  have pureDim := (Submodule.comapSubtypeEquivOfLe inG).finrank_eq
  change finrank K ((zeroSpace A 5).comap G.subtype) = WidthPureRank A 5 at pureDim
  rw [actual_width18_quintic_pure_rank_five strict ho] at pureDim
  have dims := T.finrank_range_add_finrank_ker
  rw [rg] at dims
  change 3+finrank K (LinearMap.ker T)=finrank K
    (ghostSpace (minimumInternalMaskWeights b)) at dims
  rw [finrank_ghostSpace_eq_card,minimum_internal_raw_mask_zero_sites,eight] at dims
  have kernelDim : finrank K (LinearMap.ker T)=5 := by omega
  have cap : finrank K (LinearMap.ker T) ≤
      finrank K ((zeroSpace A 5).comap G.subtype) := kernelDim.le.trans pureDim.ge
  change LinearMap.ker T=(zeroSpace A 5).comap G.subtype
  exact (Submodule.eq_of_le_of_finrank_le inc cap).symm

#print axioms actual_three_living_original_raw_read_surjective
#print axioms actual_entirely_raw_eight_donor_kernel_exact

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
