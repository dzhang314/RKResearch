module
public import ERK12WidthEighteenMinimumLiteralRawEightPenultimateMark

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def originalAllowedClockPool (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : K) : Finset (Fin 18) := by
  classical
  exact Finset.univ.filter (fun i=>(i=0 ∨ b i≠0) ∧ nodes A i=x)

theorem mem_originalAllowedClockPool {x : K} {i : Fin 18} :
    i∈originalAllowedClockPool A b x ↔ (i=0 ∨ b i≠0) ∧ nodes A i=x := by
  classical
  simp [originalAllowedClockPool]

def originalAllowedBlockMass (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : K) (w : Fin 18→K) : K :=
  ∑ i∈originalAllowedClockPool A b x,w i

private theorem reflected_eq_complement_iff {x : K} {i : Fin 18} :
    reflectedClock A i=1-x ↔ nodes A i=x := by
  change (1:K)-nodes A i=1-x ↔ nodes A i=x
  constructor
  · intro e
    have r := congrArg (fun z : K=>1-z) e
    simpa only [sub_sub_cancel] using r
  · intro e
    rw [e]

private theorem allowed_block_mass_projection {x : K} (w : Fin 18→K) :
    originalAllowedBlockMass A b x (blockMask (reflectedClock A) (1-x) w)=
      originalAllowedBlockMass A b x w := by
  classical
  unfold originalAllowedBlockMass
  apply Finset.sum_congr rfl
  intro i hi
  change (if reflectedClock A i=1-x then w i else 0)=w i
  rw [ite_eq_left (reflected_eq_complement_iff.mpr (mem_originalAllowedClockPool.mp hi).2)]

private theorem other_allowed_block_mass_projection {x a : K} (different : x≠a)
    (w : Fin 18→K) :
    originalAllowedBlockMass A b x (blockMask (reflectedClock A) (1-a) w)=0 := by
  classical
  unfold originalAllowedBlockMass
  apply Finset.sum_eq_zero
  intro i hi
  have h : reflectedClock A i≠1-a :=
    fun e=>different ((mem_originalAllowedClockPool.mp hi).2.symm.trans (reflected_eq_complement_iff.mp e))
  change (if reflectedClock A i=1-a then w i else 0)=0
  rw [ite_eq_right h]

/-- The supported dual's actual allowed mass is zero on every
literal numerical clock block, not only on singleton blocks. -/
theorem original_allowed_dual_block_mass_zero
    (stable : (minimumLiteralAllowedDual A b).map (diag (reflectedClock A))≤minimumLiteralAllowedDual A b)
    (x : K) {w : Fin 18→K} (hw : w∈minimumLiteralAllowedDual A b) :
    originalAllowedBlockMass A b x w=0 := by
  classical
  let y := reflectedClock A
  let L := minimumLiteralAllowedDual A b
  let m := blockMask y (1-x) w
  have mask : MaskInvariant y L := clock_mask_invariant
    (fun _ hv=>stable (Submodule.mem_map_of_mem hv))
  have lm : m∈L := mask _ _ hw
  have mW : m∈annih (treeSpace A 6) := (Submodule.mem_inf.mp lm).1
  have mass := mem_annih.mp mW _ (one_mem_treeSpace A 6)
  change row m (1:Fin 18→K)=0 at mass
  have supp : w∈ghostSpace (ghostIndicator (minimumInternalMaskWeights b)) :=
    (Submodule.mem_inf.mp hw).2
  calc
    originalAllowedBlockMass A b x w=originalAllowedBlockMass A b x m :=
      (allowed_block_mass_projection w).symm
    _=row m 1 := by
      simp only [originalAllowedBlockMass,row_apply,dotProduct,Pi.one_apply,mul_one]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_cases allowed : i=0 ∨ b i≠0
      · have off : y i≠1-x := fun eq=>hi (mem_originalAllowedClockPool.mpr
          ⟨allowed,reflected_eq_complement_iff.mp eq⟩)
        change (if y i=1-x then w i else 0)=0
        rw [ite_eq_right off]
      · have raw : minimumInternalMaskWeights b i=0 := by
          by_contra nz
          exact allowed ((minimum_internal_mask_nonzero_iff b i).mp nz)
        have zero := ghost_indicator_kernel_zero_on_raw supp raw
        change (if y i=1-x then w i else 0)=0
        rw [zero,ite_self]
    _=0 := mass

private theorem singleton_span_map_le
    {Y : (Fin 18→K)→ₗ[K](Fin 18→K)} {v : Fin 18→K}
    {U : Submodule K (Fin 18→K)} (hv : Y v∈U) :
    (K ∙ v : Submodule K (Fin 18→K)).map Y≤U := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul]
  exact U.smul_mem c hv

private theorem paid_line_is_clock_stable
    {Y : (Fin 18→K)→ₗ[K](Fin 18→K)} {L W : Submodule K (Fin 18→K)}
    (lw : L≤W) (ld : finrank K L=3) (wd : finrank K W=5)
    (stable : L.map Y≤L) (unstable : ¬W.map Y≤W)
    {v : Fin 18→K} (vW : v∈W) (yvW : Y v∈W) (yyvW : Y (Y v)∈W) (vL : v∉L) :
    (L⊔(K ∙ v) : Submodule K (Fin 18→K)).map Y≤L⊔(K ∙ v) := by
  let U : Submodule K (Fin 18→K) := L⊔(K ∙ v)
  have uw : U≤W := sup_le lw ((Submodule.span_singleton_le_iff_mem ..).mpr vW)
  have ud : finrank K U=4 := by
    change finrank K (L⊔(K ∙ v) : Submodule K (Fin 18→K))=4
    rw [Submodule.finrank_sup_span_singleton vL,ld]
  have yIn : Y v∈U := by
    by_contra absent
    have sw : (K ∙ Y v)≤W := (Submodule.span_singleton_le_iff_mem ..).mpr yvW
    have e : U⊔(K ∙ Y v)=W := Submodule.eq_of_le_of_finrank_le (sup_le uw sw)
      (by rw [Submodule.finrank_sup_span_singleton absent,ud,wd])
    apply unstable
    have toW : U.map Y≤W := by
      change (L⊔(K ∙ v) : Submodule K (Fin 18→K)).map Y≤W
      rw [Submodule.map_sup]
      exact sup_le (stable.trans lw) (singleton_span_map_le yvW)
    rw [←e,Submodule.map_sup]
    apply sup_le (by simpa only [e] using toW)
    apply singleton_span_map_le
    simpa only [e] using yyvW
  change (L⊔(K ∙ v) : Submodule K (Fin 18→K)).map Y≤U
  rw [Submodule.map_sup]
  exact sup_le (stable.trans (le_sup_left : L≤U)) (singleton_span_map_le yIn)

private theorem stable_hyperplane_paid_read
    {Y : (Fin 18→K)→ₗ[K](Fin 18→K)} {U W : Submodule K (Fin 18→K)}
    (uw : U≤W) (rank : finrank K W=finrank K U+1)
    (stable : U.map Y≤U) (unstable : ¬W.map Y≤W)
    {w : Fin 18→K} (wW : w∈W) (ywW : Y w∈W) :
    w∈U := by
  by_contra absent
  have sw : (K ∙ w)≤W := (Submodule.span_singleton_le_iff_mem ..).mpr wW
  have e : U⊔(K ∙ w)=W := Submodule.eq_of_le_of_finrank_le (sup_le uw sw)
    (by rw [Submodule.finrank_sup_span_singleton absent,rank])
  apply unstable
  rw [←e,Submodule.map_sup]
  apply sup_le (stable.trans (le_sup_left : U≤U⊔(K ∙ w)))
  exact singleton_span_map_le (by simpa only [e] using ywW)

variable [CharZero K]

/-- A nonzero allowed block read by any original primitive step-two
row selects one marked numerical clock. Every step-three row has
zero allowed block mass on every other clock. Two paid clock
advances of the initial row, and one of a step-three row, give
this exact shared invariant hyperplane without assuming the initial
mark came from h. Physical origin is included even when raw. -/
theorem actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {a : K} {v : Fin 18→K} (pv : v∈primitiveBack A b 2)
    (loud : originalAllowedBlockMass A b a v≠0) :
    ∀ x : K,x≠a → ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0 := by
  classical
  let W := annih (treeSpace A 6)
  let L := minimumLiteralAllowedDual A b
  let y := reflectedClock A
  let Y := diag y
  let C := monomialCredit A b
  have lw : L≤W := inf_le_left
  have ls : L.map Y≤L := actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have ld : finrank K L=3 :=
    (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
  have wd : finrank K W=5 := by
    have eq := finrank_annih (treeSpace A 6)
    rw [Fintype.card_fin] at eq
    change WidthTreeRank A 6+finrank K W=18 at eq
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at eq
    omega
  have un : ¬W.map Y≤W := actual_minimum_E6_annihilator_not_clock_invariant strict ho f6
  have v3 : Y v∈primitiveBack A b 3 :=
    adjointFlag_clock C 2 (Submodule.mem_map_of_mem pv)
  have v4 : Y (Y v)∈primitiveBack A b 4 :=
    adjointFlag_clock C 3 (Submodule.mem_map_of_mem v3)
  have vW : v∈W := primitiveBack_annih ho 6 2 (by decide) pv
  have vL : v∉L := fun inL=>loud (original_allowed_dual_block_mass_zero ls a inL)
  let U : Submodule K (Fin 18→K) := L⊔(K ∙ v)
  have uw : U≤W := sup_le lw ((Submodule.span_singleton_le_iff_mem ..).mpr vW)
  have ud : finrank K U=4 := by
    change finrank K (L⊔(K ∙ v) : Submodule K (Fin 18→K))=4
    rw [Submodule.finrank_sup_span_singleton vL,ld]
  have us : U.map Y≤U := paid_line_is_clock_stable lw ld wd ls un vW
    (primitiveBack_annih ho 6 3 (by decide) v3) (primitiveBack_annih ho 6 4 (by decide) v4) vL
  have mask : MaskInvariant y U := clock_mask_invariant
    (fun _ hu=>us (Submodule.mem_map_of_mem hu))
  let m := blockMask y (1-a) v
  have mU : m∈U := mask _ _ ((le_sup_right : (K ∙ v)≤U) (Submodule.mem_span_singleton_self v))
  have mL : m∉L := by
    intro inside
    apply loud
    rw [←allowed_block_mass_projection (A:=A) (b:=b) (x:=a) v]
    exact original_allowed_dual_block_mass_zero ls a inside
  have exactU : L⊔(K ∙ m)=U := Submodule.eq_of_le_of_finrank_le
    (sup_le (le_sup_left : L≤U) ((Submodule.span_singleton_le_iff_mem ..).mpr mU))
    (by rw [Submodule.finrank_sup_span_singleton mL,ld,ud])
  intro x dx w hw
  have yw4 : Y w∈primitiveBack A b 4 :=
    adjointFlag_clock C 3 (Submodule.mem_map_of_mem hw)
  have wU : w∈U := stable_hyperplane_paid_read uw (by rw [wd,ud]) us un
    (primitiveBack_annih ho 6 3 (by decide) hw) (primitiveBack_annih ho 6 4 (by decide) yw4)
  rw [←exactU] at wU
  obtain ⟨l,hl,n,hn,rfl⟩ := Submodule.mem_sup.mp wU
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hn
  have zeroL := original_allowed_dual_block_mass_zero ls x hl
  have zeroM : originalAllowedBlockMass A b x m=0 := other_allowed_block_mass_projection dx v
  simp only [originalAllowedBlockMass] at zeroL zeroM ⊢
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [zeroL,zeroM,mul_zero,add_zero]

#print axioms original_allowed_dual_block_mass_zero
#print axioms actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
