module

public import ERK12WidthEighteenCyclicRawDichotomy

@[expose] public section

/-! # Original physical zero-weight count in the visible cyclic mask -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual nonorigin zero-output sites with nonzero first residual,
retaining the original literal stage order and physical labels. -/
def cyclicActiveInternalRawSites (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    Finset (Fin 18) := by
  classical
  exact ((physicalZeroSites b).erase 0).filter (fun i=>firstSeed A b i≠0)

@[simp] theorem mem_cyclic_active_internal_raw_sites (i : Fin 18) :
    i∈cyclicActiveInternalRawSites A b ↔ i≠0 ∧ b i=0 ∧ firstSeed A b i≠0 := by
  classical
  simp [cyclicActiveInternalRawSites,and_assoc]

variable [CharZero K]

/-- Two active raw nonorigin physical sites cannot share one clock
in the visible stable cyclic branch. Their residual-balanced literal
pair is an anchored raw vector in the actual sixth numerical span,
so stability would force this nonzero pair into the quiet core. -/
theorem actual_minimum_cyclic_active_raw_clock_injective
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) :
    Set.InjOn (reflectedClock A) (cyclicActiveInternalRawSites A b) := by
  classical
  let g := firstSeed A b
  let Y := reflectedClock A
  intro i hi j hj eq
  by_contra ne
  obtain ⟨i0,bi,gi⟩ := (mem_cyclic_active_internal_raw_sites i).mp hi
  obtain ⟨j0,bj,gj⟩ := (mem_cyclic_active_internal_raw_sites j).mp hj
  let v : Fin 18→K := g j • coordinate i-g i • coordinate j
  have e6 : v∈treeSpace A 6 := by
    rw [←annih_annih (treeSpace A 6)]
    apply mem_annih.mpr
    intro q hq
    have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
    have band := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).1
    rw [←T.measured.backFull,band 4 (by decide)] at hq
    obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hq
    rw [row_apply,dotProduct_comm,←row_apply]
    change row (weightedEval Y g P) (g j • coordinate i-g i • coordinate j)=0
    simp only [map_sub,map_smul,row_coordinate,smul_eq_mul,weightedEval_apply]
    change Y i=Y j at eq
    rw [eq]
    ring
  have raw : v∈ghostSpace b := (ghostSpace b).sub_mem
    ((ghostSpace b).smul_mem _ (axis_in_ghostSpace bi))
    ((ghostSpace b).smul_mem _ (axis_in_ghostSpace bj))
  have anchor : v 0=0 := by
    simp [v,coordinate,i0.symm,j0.symm]
  have pure := actual_raw_anchored_E6_is_pure strict ho raw anchor e6
  have inU : v∈U := by rw [←M.sixRaw]; exact Submodule.mem_inf.mpr ⟨pure,raw⟩
  rw [M.physicalCore] at inU
  have liveMask : cyclicInternalNullWeights A b i≠0 :=
    fun z=>gi ((cyclic_internal_null_weights_zero i).mp z).2.2
  have gone : v i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp inU i)).resolve_left liveMask
  have value : v i=g j := by simp [v,coordinate,ne]
  exact gj (value.symm.trans gone)

/-- At most the literal core rank many nonorigin raw physical sites
can be active for the first residual, and the total zero weights
have at most twice that rank plus the possible original origin.
This needs the actual visible stable mask, not a pooled weight count. -/
theorem actual_minimum_cyclic_visible_raw_count
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) :
    (cyclicActiveInternalRawSites A b).card≤finrank K U ∧
      ((physicalZeroSites b).erase 0).card≤2*finrank K U ∧
      (physicalZeroSites b).card≤2*finrank K U+1 ∧
      (physicalZeroSites b).card≤7 := by
  classical
  let S := cyclicActiveInternalRawSites A b
  let C := physicalZeroSites (cyclicInternalNullWeights A b)
  let Y := reflectedClock A
  let T := S.image Y
  obtain ⟨P,pn,pdim,profile⟩ := M.profile
  have roots (z : K) (hz : z∈T) : P.eval z=0 := by
    obtain ⟨i,hi,atZ⟩ := Finset.mem_image.mp hz
    obtain ⟨_,raw,act⟩ := (mem_cyclic_active_internal_raw_sites i).mp hi
    have h := congrFun profile i
    simp only [weightedEval_apply,Pi.mul_apply,raw,zero_mul] at h
    rw [←atZ]
    exact (mul_eq_zero.mp h).resolve_right act
  have cap : T.card≤P.natDegree := by
    by_contra! tooMany
    apply pn
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T _ roots
    rw [degree_eq_natDegree pn]
    exact_mod_cast tooMany
  have inj : Set.InjOn Y S :=
    actual_minimum_cyclic_active_raw_clock_injective strict ho f6 nonaligned noEigen escape M
  have rawActive : S.card≤finrank K U := (Finset.card_image_of_injOn inj).symm.le.trans
    (cap.trans pdim)
  have cover : C∪S=(physicalZeroSites b).erase 0 := by
    ext i
    simp only [Finset.mem_union,mem_physicalZeroSites,cyclic_internal_null_weights_zero,
      mem_cyclic_active_internal_raw_sites,Finset.mem_erase,C,S]
    constructor
    · rintro (h|h) <;> exact ⟨h.1,h.2.1⟩
    · intro h
      by_cases z : firstSeed A b i=0
      · exact Or.inl ⟨h.1,h.2,z⟩
      · exact Or.inr ⟨h.1,h.2,z⟩
  have dis : Disjoint C S := Finset.disjoint_left.mpr (fun i a z=>
    ((mem_cyclic_active_internal_raw_sites i).mp z).2.2
      ((cyclic_internal_null_weights_zero i).mp (mem_physicalZeroSites.mp a)).2.2)
  have tally : ((physicalZeroSites b).erase 0).card=finrank K U+S.card := by
    rw [←cover,Finset.card_union_of_disjoint dis,M.physicalRank]
  have bound := Finset.pred_card_le_card_erase (s:=physicalZeroSites b) (a:=0)
  have rLower := M.head.lengthLower
  have rank := M.head.rank
  exact ⟨rawActive,by omega,by omega,by omega⟩

#print axioms mem_cyclic_active_internal_raw_sites
#print axioms actual_minimum_cyclic_active_raw_clock_injective
#print axioms actual_minimum_cyclic_visible_raw_count

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
