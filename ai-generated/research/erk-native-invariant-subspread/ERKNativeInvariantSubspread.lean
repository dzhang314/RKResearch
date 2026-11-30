module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace RKResearch.Certified.Graded

open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- No invariant subspace can use the unique new direction of a
noninvariant one-step spread. Otherwise F plus that subspace would
be the full spread and would itself be invariant. -/
theorem invariant_bank_inside_lower_of_unit_spread
    {F U : Submodule K V} {T : V →ₗ[K] V}
    (one : finrank K (F ⊔ F.map T : Submodule K V)≤finrank K F+1)
    (outside : ¬(F ⊔ F.map T).map T≤F ⊔ F.map T)
    (through : U≤F ⊔ F.map T) (stable : U.map T≤U) : U≤F := by
  let S : Submodule K V := F ⊔ F.map T
  intro w hw
  by_contra wOut
  have line : K∙w≤U := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
  have grow := Submodule.finrank_sup_span_singleton wOut
  have used : F ⊔ K∙w≤F ⊔ U :=
    sup_le_sup le_rfl line
  have rk := Submodule.finrank_mono used
  rw [grow] at rk
  have full : F ⊔ U=S := Submodule.eq_of_le_of_finrank_le
    (sup_le le_sup_left through) (by
      change finrank K (F ⊔ F.map T : Submodule K V)≤finrank K (F ⊔ U : Submodule K V)
      exact one.trans rk)
  apply outside
  rintro _ ⟨v,hv,rfl⟩
  change v∈S at hv
  rw [←full] at hv
  obtain ⟨a,ha,d,hd,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact S.add_mem ((show F.map T≤S from le_sup_right) (Submodule.mem_map_of_mem ha))
    (through (stable (Submodule.mem_map_of_mem hd)))

#print axioms invariant_bank_inside_lower_of_unit_spread

end RKResearch.Certified.Graded
end
