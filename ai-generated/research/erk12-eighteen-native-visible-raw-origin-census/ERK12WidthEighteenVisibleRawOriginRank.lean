module
public import ERK12WidthEighteenVisibleExactCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The actual (zero or one) rank of physical origin on the full
raw numerical sextic bank. It is not a numerical clock-zero count. -/
abbrev sharpRawOriginReadRank (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18 → K) : ℕ :=
  finrank K (((LinearMap.proj (0:Fin 18)).domRestrict (ghostSpace b ⊓ treeSpace A 6)).range)

omit [CharZero K] in
theorem actual_sharp_raw_origin_rank_exact
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) :
    sharpRawOriginReadRank A b ≤ 1 ∧
      (b 0 ≠ 0 → sharpRawOriginReadRank A b=0) ∧
      finrank K (ghostSpace b ⊓ treeSpace A 6 : Submodule K (Fin 18→K))=
        finrank K (sharpRawSextic A b)+sharpRawOriginReadRank A b := by
  let Z : Submodule K (Fin 18→K) := ghostSpace b ⊓ treeSpace A 6
  let D := sharpRawSextic A b
  let O := (LinearMap.proj (0:Fin 18)).domRestrict Z
  have subset : D ≤ Z := le_inf inf_le_right (inf_le_left.trans (zeroSpace_le_treeSpace A 6))
  have kernel : LinearMap.ker O=D.comap Z.subtype := by
    ext v
    change (v:Fin 18→K) 0=0 ↔ (v:Fin 18→K) ∈ D
    obtain ⟨raw,tree⟩ := Submodule.mem_inf.mp v.property
    exact ⟨fun point=>Submodule.mem_inf.mpr ⟨actual_raw_anchored_E6_is_pure strict ho raw point tree,raw⟩,
      fun pure=>origin_zeroSpace strict 6 (Submodule.mem_inf.mp pure).1⟩
  have dim := O.finrank_range_add_finrank_ker
  rw [kernel,(Submodule.comapSubtypeEquivOfLe subset).finrank_eq] at dim
  have cap : finrank K O.range ≤ 1 := by
    simpa only [Module.finrank_self] using Submodule.finrank_le O.range
  have no (live : b 0 ≠ 0) : finrank K O.range=0 := by
    apply Submodule.finrank_eq_zero.mpr
    apply bot_unique
    rintro _ ⟨v,rfl⟩
    rw [Submodule.mem_bot]
    change (v:Fin 18→K) 0=0
    have raw : (v:Fin 18→K) ∈ ghostSpace b := (Submodule.mem_inf.mp v.property).1
    exact (mul_eq_zero.mp (mem_ghostSpace.mp raw 0)).resolve_left live
  exact ⟨cap,no,by change finrank K Z=finrank K D+finrank K O.range; omega⟩

#print axioms actual_sharp_raw_origin_rank_exact
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
