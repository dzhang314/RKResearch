module
public import RKCert.ReviewedNative.Chronological.InvariantClockQuotient

public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- A split quotient with no assumption that the full original row
space kills the kernel. Intersect the row space with the pullback range
first, and use annihilator matching to lift the mixed condition. -/
theorem mixed_split_quotient {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E]
    (X B : E →ₗ[K] E) (U : Submodule K E) (V : Submodule K (Dual K E))
    (hBU : ∀ z∈U,B z∈U) (hBV : ∀ f∈V,B.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,commutatorResidual X B z∈U)
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E) (X₁ B₁ : F →ₗ[K] F)
    (hs : π.comp ι=LinearMap.id)
    (hx : π.comp X=X₁.comp π) (hb : π.comp B=B₁.comp π) :
    let U₁ := U.map π
    let V₀ := V ⊓ π.dualMap.range
    let V₁ := V₀.map ι.dualMap
    (∀ y∈U₁,B₁ y∈U₁) ∧
    (∀ f∈V₁,B₁.dualMap f∈V₁) ∧
    (∀ y∈V₁.dualCoannihilator,commutatorResidual X₁ B₁ y∈U₁) ∧
    finrank K V₁=finrank K V₀ := by
  intro U₁ V₀ V₁
  have hker : π.ker≤V₀.dualCoannihilator := by
    intro z hz
    apply (Submodule.mem_dualCoannihilator z).mpr
    intro f hf
    obtain ⟨g,rfl⟩ := hf.2
    change g (π z)=0
    rw [LinearMap.mem_ker.mp hz,map_zero]
  have hBV₀ : ∀ f∈V₀,B.dualMap f∈V₀ := by
    intro f hf
    refine ⟨hBV f hf.1,?_⟩
    obtain ⟨g,rfl⟩ := hf.2
    refine ⟨B₁.dualMap g,?_⟩
    apply LinearMap.ext
    intro z
    change g (B₁ (π z))=g (π (B z))
    exact congrArg g ((LinearMap.congr_fun hb z).symm)
  have hi (y : F) : π (ι y)=y := LinearMap.congr_fun hs y
  have hrow (f : Dual K E) (hf : f∈V₀) (z : E) : f (ι (π z))=f z := by
    obtain ⟨g,rfl⟩ := hf.2
    change g (π (ι (π z)))=g (π z)
    rw [hi]
  refine ⟨?_,?_,?_,invariant_clock_quotient_row_dimension V₀ π ι hker hs⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨B z,hBU z hz,LinearMap.congr_fun hb z⟩
  · rintro _ ⟨f,hf,rfl⟩
    refine ⟨B.dualMap f,hBV₀ f hf,?_⟩
    apply LinearMap.ext
    intro y
    change f (B (ι y))=f (ι (B₁ y))
    calc
      f (B (ι y)) = f (ι (π (B (ι y)))) := (hrow f hf _).symm
      _ = f (ι (B₁ y)) := by
        rw [show π (B (ι y))=B₁ (π (ι y)) from LinearMap.congr_fun hb _,hi]
  · intro y hy
    have hmatch : ∃ z∈V.dualCoannihilator,π z=π (ι y) := by
      apply (exists_matching_iff_mem_dualCoannihilator π V.dualCoannihilator (ι y)).mpr
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq]
      apply (Submodule.mem_dualCoannihilator (ι y)).mpr
      intro f hf
      exact (Submodule.mem_dualCoannihilator y).mp hy _ (Submodule.mem_map_of_mem
        (show f∈V₀ from ⟨hf.2,hf.1⟩))
    obtain ⟨z,hz,he⟩ := hmatch
    rw [hi] at he
    refine ⟨commutatorResidual X B z,hQ z hz,?_⟩
    have hzx (w : E) : π (X w)=X₁ (π w) := LinearMap.congr_fun hx w
    have hzb (w : E) : π (B w)=B₁ (π w) := LinearMap.congr_fun hb w
    change π (X (B z)-B (X z)-B (B z))=X₁ (B₁ y)-B₁ (X₁ y)-B₁ (B₁ y)
    rw [map_sub,map_sub,hzx,hzb,hzb,hzx,hzb,hzb,he]

end
end RKResearch.Certified.Graded.Chronological
