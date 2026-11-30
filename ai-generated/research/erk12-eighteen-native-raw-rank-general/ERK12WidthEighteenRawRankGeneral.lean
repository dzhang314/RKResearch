module
public import ERKNativeWeightedMaskRank
public import ERK12WidthEighteenRawNumericalRank

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem ghost_indicator_fixes_ghost {a v : Fin 18 → K} (raw : v ∈ ghostSpace a) :
    diag (ghostIndicator a) v=v := by
  classical
  rw [ghostIndicator_row]
  ext i
  by_cases yes : a i=0
  · simp [ghostRestrictRow,yes]
  · have zero := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left yes
    simp [ghostRestrictRow,yes,zero]

variable [CharZero K]

/-- Full original numerical mask rate, including genuine fewer-than-four
active labels. Only the actual physical coordinates selected by a change. -/
theorem actual_sharp_masked_numerical_rank_general
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (a : Fin 18 → K) :
    finrank K (ghostSpace a ⊓ treeSpace A 6 : Submodule K (Fin 18 → K))+
      min 4 (weightedSites (reflectedClock A) (sharpMaskedH A b a)).card=
      finrank K (ghostSpace a) := by
  let Y := reflectedClock A
  let h := quadraticSeed A b
  let W := weightedBand Y h 4
  let R := weightedBand Y (sharpMaskedH A b a) 4
  have full : annih (treeSpace A 6)=W := (actual_sharp_reverse_h_band strict ho f6).2.1
  have projected : W.map (diag (ghostIndicator a))=R := masked_weightedBand_eq _ _ _ _
  have rawR : R ≤ ghostSpace a := by
    rw [←projected]
    rintro _ ⟨v,_,rfl⟩
    apply mem_ghostSpace.mpr
    intro i
    rw [ghostIndicator_row]
    classical
    by_cases raw : a i=0
    · rw [raw,zero_mul]
    · simp [ghostRestrictRow,raw]
  have same : ghostSpace a ⊓ treeSpace A 6=ghostSpace a ⊓ annih R := by
    ext v
    simp only [Submodule.mem_inf]
    constructor
    · rintro ⟨raw,original⟩
      refine ⟨raw,mem_annih.mpr (fun r hr=>?_ )⟩
      rw [←projected] at hr
      obtain ⟨w,hw,rfl⟩ := hr
      rw [row_apply,dotProduct_comm,←row_apply,row_diag,ghost_indicator_fixes_ghost raw]
      exact mem_annih.mp (full.symm ▸ hw) _ original
    · rintro ⟨raw,known⟩
      refine ⟨raw,?_⟩
      rw [←annih_annih (treeSpace A 6)]
      apply mem_annih.mpr
      intro w hw
      have masked : diag (ghostIndicator a) w ∈ R := by
        rw [←projected]
        exact Submodule.mem_map_of_mem (full ▸ hw)
      rw [row_apply,dotProduct_comm,←row_apply,←ghost_indicator_fixes_ghost raw,←row_diag]
      rw [row_apply,dotProduct_comm,←row_apply]
      exact mem_annih.mp known _ masked
  have dims := finrank_ghost_restricted_annihilator rawR
  rw [←same] at dims
  change finrank K (ghostSpace a ⊓ treeSpace A 6 : Submodule K (Fin 18 → K))+
    finrank K (weightedBand Y (sharpMaskedH A b a) 4)=_ at dims
  rw [weightedBand_rank_min] at dims
  exact dims

/-- The exact anchor sheds at most one dimension in the actual raw
numerical E6; the kernel is the original raw pure sextic. -/
theorem actual_width18_raw_numerical_origin_debt
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) :
    finrank K (ghostSpace b ⊓ treeSpace A 6 : Submodule K (Fin 18 → K)) ≤
      finrank K (sharpRawSextic A b)+1 := by
  let Z : Submodule K (Fin 18 → K) := ghostSpace b ⊓ treeSpace A 6
  let D := sharpRawSextic A b
  let r := (LinearMap.proj (0:Fin 18)).domRestrict Z
  have subset : D ≤ Z := le_inf inf_le_right (inf_le_left.trans (zeroSpace_le_treeSpace A 6))
  have ker : LinearMap.ker r=D.comap Z.subtype := by
    ext v
    change (v:Fin 18 → K) 0=0 ↔ (v:Fin 18 → K) ∈ D
    obtain ⟨ghost,numerical⟩ := Submodule.mem_inf.mp v.property
    constructor
    · intro zero
      exact Submodule.mem_inf.mpr
        ⟨actual_raw_anchored_E6_is_pure strict ho ghost zero numerical,ghost⟩
    · intro pure
      exact origin_zeroSpace strict 6 (Submodule.mem_inf.mp pure).1
  have range : finrank K r.range ≤ 1 := by
    simpa only [Module.finrank_self] using Submodule.finrank_le r.range
  have dim := r.finrank_range_add_finrank_ker
  rw [ker,(Submodule.comapSubtypeEquivOfLe subset).finrank_eq] at dim
  change finrank K Z≤finrank K D+1
  omega

#print axioms actual_sharp_masked_numerical_rank_general
#print axioms actual_width18_raw_numerical_origin_debt

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
