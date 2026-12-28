module

public import RKCert.ReviewedNative.Chronological.ReducedPivotFrame
import Mathlib.Tactic.Abel

@[expose] public section

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- The commutator residual on a pair of endomorphisms. -/
def commutatorResidual (X B : E →ₗ[K] E) : E →ₗ[K] E :=
  X.comp B - B.comp X - B.comp B

/-- A quotient section need not commute with the primitive. Its
failure to do so is exactly the extra term in the compressed
commutator residual. -/
theorem quotient_commutator_defect
    (X B : E →ₗ[K] E) (π : E →ₗ[K] F) (ι : F →ₗ[K] E) (B₁ : F →ₗ[K] F)
    (hsplit : π.comp ι=LinearMap.id) (hdesc : π.comp B=B₁.comp π) :
    commutatorResidual ((π.comp X).comp ι) B₁ =
      (π.comp (commutatorResidual X B)).comp ι -
      (π.comp X).comp (B.comp ι - ι.comp B₁) := by
  have hb (z : E) : π (B z)=B₁ (π z) := LinearMap.congr_fun hdesc z
  have hi (z : F) : π (ι z)=z := LinearMap.congr_fun hsplit z
  apply LinearMap.ext
  intro v
  simp only [commutatorResidual,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
  rw [hb (X (ι v)),hb (B (ι v)),hb (ι v),hi v]
  abel

/-- The first elimination in the mixed quotient estimate. All spaces
are expressed intrinsically; separate pivot-coordinate lemmas
supply the diagonal and lower triangular matrix representatives. -/
theorem quotient_commutator_invariant_spaces
    (X B : E →ₗ[K] E) (A C : Submodule K E)
    (hAC : A≤C)
    (hBA : ∀ z∈A, B z∈A) (hBC : ∀ z∈C, B z∈C)
    (hXA : ∀ z∈A, X z∈C)
    (hQ : ∀ z∈C, commutatorResidual X B z∈A)
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E) (B₁ : F →ₗ[K] F)
    (hker : π.ker=A) (hsplit : π.comp ι=LinearMap.id) (hdesc : π.comp B=B₁.comp π) :
    let C₁ := C.map π
    let U₁ := A.map (π.comp X)
    let X₁ := (π.comp X).comp ι
    U₁≤C₁ ∧ (∀ y∈U₁, B₁ y∈U₁) ∧ (∀ y∈C₁, B₁ y∈C₁) ∧
    (∀ y∈C₁, commutatorResidual X₁ B₁ y∈U₁) := by
  intro C₁ U₁ X₁
  have hb (z : E) : π (B z)=B₁ (π z) := LinearMap.congr_fun hdesc z
  have hi (z : F) : π (ι z)=z := LinearMap.congr_fun hsplit z
  have hkill (z : E) (hz : z∈A) : π z=0 := LinearMap.mem_ker.mp (hker ▸ hz)
  have hA (z : E) (hz : π z=0) : z∈A := hker ▸ LinearMap.mem_ker.mpr hz
  have hC (y : F) (hy : y∈C₁) : ι y∈C := by
    obtain ⟨z,hz,rfl⟩ := hy
    have he : ι (π z)-z∈A := hA _ (by rw [map_sub,hi,sub_self])
    have hh := C.add_mem (hAC he) hz
    rwa [sub_add_cancel] at hh
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨X z,hXA z hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨B z,hBA z hz,?_⟩
    change π (X (B z)) = B₁ (π (X z))
    rw [← hb]
    have he := hkill _ (hQ z (hAC hz))
    simp only [commutatorResidual,LinearMap.sub_apply,LinearMap.comp_apply,map_sub] at he
    rw [hkill _ (hBA _ (hBA z hz)),sub_zero,sub_eq_zero] at he
    exact he
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨B z,hBC z hz,hb z⟩
  · intro y hy
    let a := B (ι y)-ι (B₁ y)
    have ha : a∈A := hA _ (by dsimp [a]; rw [map_sub,hb,hi,hi,sub_self])
    refine ⟨-a,A.neg_mem ha,?_⟩
    rw [quotient_commutator_defect X B π ι B₁ hsplit hdesc]
    change π (X (-a)) = π (commutatorResidual X B (ι y))-π (X a)
    rw [hkill _ (hQ _ (hC y hy)),zero_sub,map_neg,map_neg]

/-- The second elimination: on inputs whose clock image stays
inside the invariant subspace, compression does not change the
commutator residual. The clock itself need not preserve the
whole subspace. -/
theorem restriction_commutator_of_clock_image
    (X B : E →ₗ[K] E) (π : E →ₗ[K] F) (ι : F →ₗ[K] E) (B₁ : F →ₗ[K] F)
    (hsplit : π.comp ι=LinearMap.id) (hInv : B.comp ι=ι.comp B₁)
    (y : F) (hy : ι (π (X (ι y)))=X (ι y)) :
    commutatorResidual ((π.comp X).comp ι) B₁ y =
      π (commutatorResidual X B (ι y)) := by
  have hb (z : F) : B (ι z)=ι (B₁ z) := LinearMap.congr_fun hInv z
  have hi (z : F) : π (ι z)=z := LinearMap.congr_fun hsplit z
  have h₁ : π (B (X (ι y)))=B₁ (π (X (ι y))) := by
    calc
      π (B (X (ι y)))=π (B (ι (π (X (ι y))))) := by rw [hy]
      _=B₁ (π (X (ι y))) := by rw [hb,hi]
  have h₂ : π (B (B (ι y)))=B₁ (B₁ y) := by rw [hb,hb,hi]
  simp only [commutatorResidual,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
  rw [h₁,h₂,hb y]

/-- Intrinsic second elimination. Escape functionals are the
annihilator of C composed with the clock, restricted to C. These
form an invariant row space; the residual of the compressed pair
maps their common kernel into the invariant column space. -/
theorem restriction_commutator_invariant_spaces
    (X B : E →ₗ[K] E) (U C : Submodule K E)
    (hUC : U≤C) (hBU : ∀ z∈U, B z∈U)
    (hQ : ∀ z∈C, commutatorResidual X B z∈U)
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E) (B₁ : F →ₗ[K] F)
    (hsplit : π.comp ι=LinearMap.id) (hrange : ι.range=C)
    (hInv : B.comp ι=ι.comp B₁) :
    let U₂ := U.map π
    let V₂ := C.dualAnnihilator.map ((X.comp ι).dualMap)
    let X₂ := (π.comp X).comp ι
    (∀ y∈U₂, B₁ y∈U₂) ∧ (∀ l∈V₂, B₁.dualMap l∈V₂) ∧
    (∀ y∈V₂.dualCoannihilator, commutatorResidual X₂ B₁ y∈U₂) := by
  intro U₂ V₂ X₂
  have hb (z : F) : B (ι z)=ι (B₁ z) := LinearMap.congr_fun hInv z
  have hi (z : F) : π (ι z)=z := LinearMap.congr_fun hsplit z
  have hι (z : F) : ι z ∈ C := hrange ▸ LinearMap.mem_range_self ι z
  have hBC (z : E) (hz : z∈C) : B z∈C := by
    obtain ⟨y,rfl⟩ := hrange.symm ▸ hz
    rw [hb]
    exact hι (B₁ y)
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨B z,hBU z hz,?_⟩
    obtain ⟨y,rfl⟩ := hrange.symm ▸ hUC hz
    rw [hb,hi,hi]
  · rintro _ ⟨l,hl,rfl⟩
    refine ⟨B.dualMap l,?_,?_⟩
    · apply (Submodule.mem_dualAnnihilator (B.dualMap l)).mpr
      intro z hz
      exact (Submodule.mem_dualAnnihilator l).mp hl _ (hBC z hz)
    · ext y
      change l (B (X (ι y)))=l (X (ι (B₁ y)))
      rw [← hb y]
      have e := ((Submodule.mem_dualAnnihilator l).mp hl) _
        (hUC (hQ _ (hι y)))
      have hzero := ((Submodule.mem_dualAnnihilator l).mp hl) _
        (hBC _ (hBC _ (hι y)))
      simp only [commutatorResidual,LinearMap.sub_apply,LinearMap.comp_apply,map_sub] at e
      rw [hzero,sub_zero,sub_eq_zero] at e
      exact e.symm
  · intro y hy
    have hx : X (ι y) ∈ C := by
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=C),
        Submodule.mem_dualCoannihilator]
      intro l hl
      exact ((Submodule.mem_dualCoannihilator y).mp hy) _ (Submodule.mem_map_of_mem hl)
    obtain ⟨z,hz⟩ := hrange.symm ▸ hx
    have hclock : ι (π (X (ι y)))=X (ι y) := by rw [← hz,hi]
    rw [restriction_commutator_of_clock_image X B π ι B₁ hsplit hInv y hclock]
    exact Submodule.mem_map_of_mem (hQ _ (hι y))

/-- Rank-nullity for a physical image of a subspace containing the
quotient kernel. -/
theorem quotient_image_dimension [FiniteDimensional K E]
    (A W : Submodule K E) (π : E →ₗ[K] F) (hker : π.ker=A) (hAW : A≤W) :
    finrank K (W.map π) + finrank K A = finrank K W := by
  have h := (π.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (W.equivSubtypeMap (π.ker.comap W.subtype)).finrank_eq,
    Submodule.map_comap_subtype,hker,inf_eq_right.mpr hAW] at h
  exact h

/-- Dimension accounting for the escape image of X across a quotient
with kernel A. The identity avoids truncated natural subtraction. -/
theorem quotient_escape_dimension [FiniteDimensional K E]
    (X : E →ₗ[K] E) (A : Submodule K E) (π : E →ₗ[K] F) (hker : π.ker=A) :
    finrank K (A.map (π.comp X)) + finrank K A =
      finrank K (A ⊔ A.map X : Submodule K E) := by
  have h := quotient_image_dimension A (A⊔A.map X) π hker le_sup_left
  have hbot : A.map π=⊥ := by
    apply bot_unique
    rintro _ ⟨z,hz,rfl⟩
    have hzero : π z=0 := LinearMap.mem_ker.mp (hker.symm ▸ hz)
    rw [hzero]
    exact Submodule.zero_mem _
  rw [Submodule.map_sup,hbot,bot_sup_eq,← Submodule.map_comp] at h
  exact h

/-- Quotienting by A does not alter the clock boundary dimension
of C when A is contained in C and X A is contained in C. -/
theorem quotient_boundary_dimension [FiniteDimensional K E]
    (X : E →ₗ[K] E) (A C : Submodule K E) (π : E →ₗ[K] F) (ι : F →ₗ[K] E)
    (hAC : A≤C) (hXA : ∀ z∈A, X z∈C) (hker : π.ker=A)
    (hsplit : π.comp ι=LinearMap.id) :
    let C₁ := C.map π
    let X₁ := (π.comp X).comp ι
    finrank K (C₁⊔C₁.map X₁ : Submodule K F)+finrank K C =
      finrank K (C⊔C.map X : Submodule K E)+finrank K C₁ := by
  intro C₁ X₁
  have hi (y : F) : π (ι y)=y := LinearMap.congr_fun hsplit y
  have he (z : E) : ι (π z)-z∈A := hker ▸ LinearMap.mem_ker.mpr
    (by rw [map_sub,hi,sub_self])
  have himage : (C⊔C.map X).map π = C₁⊔C₁.map X₁ := by
    rw [Submodule.map_sup]
    apply le_antisymm
    · apply sup_le le_sup_left
      rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have ha : X (ι (π z)-z)∈C := hXA _ (he z)
      have hleft : π (-X (ι (π z)-z)) ∈ C₁ :=
        ⟨_,C.neg_mem ha,rfl⟩
      have hright : X₁ (π z)∈C₁.map X₁ :=
        ⟨_,⟨z,hz,rfl⟩,rfl⟩
      refine Submodule.mem_sup.mpr ⟨_,hleft,_,hright,?_⟩
      change π (-X (ι (π z)-z))+π (X (ι (π z)))=π (X z)
      simp only [map_neg,map_sub]
      abel
    · apply sup_le le_sup_left
      rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have hcz : ι (π z)∈C := by
        have hh := C.add_mem (hAC (he z)) hz
        rwa [sub_add_cancel] at hh
      exact Submodule.mem_sup_right ⟨_,⟨_,hcz,rfl⟩,rfl⟩
  have hW := quotient_image_dimension A (C⊔C.map X) π hker (hAC.trans le_sup_left)
  have hC := quotient_image_dimension A C π hker hAC
  rw [himage] at hW
  change finrank K C₁ + finrank K A=finrank K C at hC
  omega

/-- The space of restricted clock-escape functionals has the same
dimension as the clock escape image in the quotient. -/
theorem restriction_escape_dimension [FiniteDimensional K E]
    (X : E →ₗ[K] E) (C : Submodule K E) (ι : F →ₗ[K] E)
    (hrange : ι.range=C) :
    finrank K (C.dualAnnihilator.map ((X.comp ι).dualMap)) + finrank K C =
      finrank K (C ⊔ C.map X : Submodule K E) := by
  let T := C.mkQ.comp (X.comp ι)
  have hv : T.dualMap.range=C.dualAnnihilator.map ((X.comp ι).dualMap) := by
    dsimp [T]
    rw [← LinearMap.dualMap_comp_dualMap,LinearMap.range_comp,
      LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.ker_mkQ]
  have ht : T.range=C.map (C.mkQ.comp X) := by
    dsimp [T]
    rw [← LinearMap.comp_assoc,LinearMap.range_comp,hrange]
  rw [← hv,LinearMap.finrank_range_dualMap_eq_finrank_range,ht]
  exact quotient_escape_dimension X C C.mkQ C.ker_mkQ

/-- The column and row escape spaces in the two eliminations have
exactly the original two boundary dimensions. -/
theorem two_elimination_dimension_budget [FiniteDimensional K E]
    (X : E →ₗ[K] E) (A C : Submodule K E)
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E)
    (hAC : A≤C) (hXA : ∀ z∈A, X z∈C) (hker : π.ker=A)
    (hsplit : π.comp ι=LinearMap.id)
    {G : Type*} [AddCommGroup G] [Module K G]
    (j : G →ₗ[K] F) (hj : j.range=C.map π) :
    let C₁ := C.map π
    let X₁ := (π.comp X).comp ι
    let U₁ := A.map (π.comp X)
    let V₂ := C₁.dualAnnihilator.map ((X₁.comp j).dualMap)
    finrank K U₁+finrank K V₂+finrank K A+finrank K C =
      finrank K (A⊔A.map X : Submodule K E)+finrank K (C⊔C.map X : Submodule K E) := by
  intro C₁ X₁ U₁ V₂
  have hF : FiniteDimensional K F :=
    FiniteDimensional.of_surjective π (fun y => ⟨ι y,LinearMap.congr_fun hsplit y⟩)
  have hU := quotient_escape_dimension X A π hker
  have hC := quotient_boundary_dimension X A C π ι hAC hXA hker hsplit
  have hV := restriction_escape_dimension X₁ C₁ j hj
  change finrank K U₁+finrank K A=finrank K (A⊔A.map X : Submodule K E) at hU
  change finrank K (C₁⊔C₁.map X₁ : Submodule K F)+finrank K C =
    finrank K (C⊔C.map X : Submodule K E)+finrank K C₁ at hC
  change finrank K V₂+finrank K C₁=finrank K (C₁⊔C₁.map X₁ : Submodule K F) at hV
  omega

end RKResearch.Certified.Graded.Chronological
