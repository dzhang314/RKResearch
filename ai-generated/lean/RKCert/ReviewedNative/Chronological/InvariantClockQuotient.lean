module

public import RKCert.ReviewedNative.Chronological.SeparatedClockOrbit
import Mathlib.Tactic.Abel

public section

namespace RKResearch.Certified.Graded.Chronological

open Module
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F]

/-- Descending along an X- and B-invariant subspace annihilated by
the row space preserves the mixed residual hypothesis. -/
theorem invariant_clock_quotient
    (X B : E →ₗ[K] E) (U : Submodule K E) (V : Submodule K (Dual K E))
    (hBU : ∀ z∈U, B z∈U) (hBV : ∀ f∈V, B.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator, commutatorResidual X B z∈U)
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E)
    (X₁ B₁ : F →ₗ[K] F)
    (hπ : π.ker≤V.dualCoannihilator)
    (hsplit : π.comp ι=LinearMap.id)
    (hX : π.comp X=X₁.comp π) (hB : π.comp B=B₁.comp π) :
    let U₁ := U.map π
    let V₁ := V.map ι.dualMap
    (∀ y∈U₁, B₁ y∈U₁) ∧
    (∀ l∈V₁, B₁.dualMap l∈V₁) ∧
    (∀ y∈V₁.dualCoannihilator, commutatorResidual X₁ B₁ y∈U₁) := by
  intro U₁ V₁
  have hi (y : F) : π (ι y)=y := LinearMap.congr_fun hsplit y
  have hx (z : E) : π (X z)=X₁ (π z) := LinearMap.congr_fun hX z
  have hb (z : E) : π (B z)=B₁ (π z) := LinearMap.congr_fun hB z
  have hl (l : Dual K E) (hl : l∈V) (z : E) : l (ι (π z))=l z := by
    have hm : ι (π z)-z∈π.ker := LinearMap.mem_ker.mpr (by rw [map_sub,hi,sub_self])
    have hh := (Submodule.mem_dualCoannihilator _).mp (hπ hm) l hl
    rwa [map_sub,sub_eq_zero] at hh
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨B z,hBU z hz,hb z⟩
  · rintro _ ⟨l,hlV,rfl⟩
    refine ⟨B.dualMap l,hBV l hlV,?_⟩
    ext y
    change l (B (ι y))=l (ι (B₁ y))
    rw [← hi y,← hb,hi,hl l hlV]
  · intro y hy
    have hι : ι y∈V.dualCoannihilator := by
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro l hlV
      exact (Submodule.mem_dualCoannihilator y).mp hy _ (Submodule.mem_map_of_mem hlV)
    have hcomm : π (commutatorResidual X B (ι y)) =
        commutatorResidual X₁ B₁ y := by
      simp only [commutatorResidual, LinearMap.sub_apply, LinearMap.comp_apply,map_sub,hx,hb,hi]
    exact ⟨_,hQ _ hι,hcomm⟩

/-- The descended row space is no larger; restriction to the
quotient section is injective on V when V annihilates the kernel. -/
theorem invariant_clock_quotient_row_dimension [FiniteDimensional K E]
    (V : Submodule K (Dual K E))
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E)
    (hπ : π.ker≤V.dualCoannihilator) (hsplit : π.comp ι=LinearMap.id) :
    finrank K (V.map ι.dualMap)=finrank K V := by
  have hh : Function.Injective (ι.dualMap.domRestrict V) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro l hl
    apply Subtype.ext
    ext z
    have hm : ι (π z)-z∈π.ker := LinearMap.mem_ker.mpr (by
      rw [map_sub]
      have hh : π (ι (π z))=π z := LinearMap.congr_fun hsplit (π z)
      rw [hh,sub_self])
    have he := (Submodule.mem_dualCoannihilator _).mp (hπ hm) l.val l.property
    have hz : l.val (ι (π z))=0 := LinearMap.congr_fun hl (π z)
    change l.val z=0
    rw [map_sub,hz,zero_sub,neg_eq_zero] at he
    exact he
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ hh).finrank_eq.symm

/-- A nonzero vector common to the original column space and the
quotient kernel strictly decreases the column dimension. -/
theorem invariant_clock_quotient_column_drop [FiniteDimensional K E]
    (U : Submodule K E) (π : E →ₗ[K] F)
    (w : E) (hw : w∈U) (hπw : π w=0) (hn : w≠0) :
    finrank K (U.map π)<finrank K U := by
  have h := (π.domRestrict U).finrank_range_add_finrank_ker
  have hnker : (π.domRestrict U).ker≠⊥ := by
    intro he
    have hz : (⟨w,hw⟩ : U)∈(π.domRestrict U).ker := LinearMap.mem_ker.mpr hπw
    rw [he,Submodule.mem_bot] at hz
    exact hn (congrArg Subtype.val hz)
  have hp : 0<finrank K (π.domRestrict U).ker := Nat.pos_of_ne_zero
    (fun he => hnker (Submodule.finrank_eq_zero.mp he))
  rw [LinearMap.range_domRestrict] at h
  omega

end RKResearch.Certified.Graded.Chronological
