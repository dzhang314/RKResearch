module
public import ERK12WidthEighteenMinimumEntireRawDonorColumns
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The exact three chronological living readers; the third is
latest, and every living row before it has clock zero or one of the
first two observed nonzero clocks. Repeated physical readings of
either earlier clock are allowed. -/
structure EarlyThreeLivingDonorRows (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (ix : Fin 3→Fin 18) : Prop where
  beforeThird : ∀ q,ix q ≤ ix 2
  live : ∀ q,b (ix q)≠0
  nonzero : ∀ q,nodes A (ix q)≠0
  separate : Function.Injective (fun q=>nodes A (ix q))
  paidPrefix : ∀ i < ix 2,b i≠0 →
    nodes A i=0 ∨ nodes A i=nodes A (ix 0) ∨ nodes A i=nodes A (ix 1)

/-- Entirely raw F6 and three actual early living nonzero clocks
force at least eight internal zero weights. The original raw
donor map has rank at least three, but its kernel still contains
all five actual pure quintic directions. -/
theorem actual_entirely_raw_three_living_donor_rank_floor
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) {ix : Fin 3→Fin 18}
    (E : EarlyThreeLivingDonorRows A b ix) :
    8≤((physicalZeroSites b).erase 0).card := by
  classical
  let a := minimumInternalMaskWeights b
  let G := ghostSpace a
  let x := nodes A (ix 0)
  let y := nodes A (ix 1)
  let z := nodes A (ix 2)
  let M := earlyRawDonorMatrix x y z
  let T : G→ₗ[K] (Fin 3→K) :=
    (LinearMap.pi (fun q=>(LinearMap.proj (ix q)).comp (mat A))).comp G.subtype
  let P (k : Fin 3) : G :=
    ⟨diag (ghostIndicator a) (earlyRawDonorPayload A x y k),
      ghost_axis_mask_image_is_raw a _⟩
  have observed (q k : Fin 3) : T (P k) q=M q k := by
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
  have surj : Function.Surjective T := by
    intro v
    have onto : Function.Surjective M.mulVec :=
      (Matrix.mulVec_surjective_iff_isUnit (A:=M)).mpr
        ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr det))
    obtain ⟨r,agree⟩ := onto v
    refine ⟨∑ k,r k • P k,?_⟩
    rw [map_sum]
    funext q
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,observed]
    simpa only [Matrix.mulVec,dotProduct,mul_comm] using congrFun agree q
  have rg : finrank K T.range=3 := by
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_fin_fun]
  have inG : zeroSpace A 5≤G := by
    intro v hv
    have f6 := zeroSpace_mono A (by decide : 5≤6) hv
    have z : v∈zeroSpace A 6⊓ghostSpace b := Submodule.mem_inf.mpr ⟨f6,raw f6⟩
    rw [actual_anchored_raw_six_eq_internal_mask strict ho] at z
    exact (Submodule.mem_inf.mp z).1
  have ker : (zeroSpace A 5).comap G.subtype≤LinearMap.ker T := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    funext q
    change mat A (v:Fin 18→K) (ix q)=0
    have p : (v:Fin 18→K)∈zeroSpace A 5 := hv
    have aP := raw (mat_zeroSpace_charZero A 5 p)
    exact (mul_eq_zero.mp (mem_ghostSpace.mp aP (ix q))).resolve_left (E.live q)
  have gain := Submodule.finrank_mono ker
  rw [(Submodule.comapSubtypeEquivOfLe inG).finrank_eq] at gain
  change WidthPureRank A 5≤finrank K (LinearMap.ker T) at gain
  rw [actual_width18_quintic_pure_rank_five strict ho] at gain
  have dims := T.finrank_range_add_finrank_ker
  rw [rg] at dims
  change 3+finrank K (LinearMap.ker T)=finrank K
    (ghostSpace (minimumInternalMaskWeights b)) at dims
  rw [finrank_ghostSpace_eq_card,minimum_internal_raw_mask_zero_sites] at dims
  omega

#print axioms actual_entirely_raw_three_living_donor_rank_floor

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
