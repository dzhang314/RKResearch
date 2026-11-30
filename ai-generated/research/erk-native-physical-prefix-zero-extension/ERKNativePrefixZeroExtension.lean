module
public import RKCert.ReviewedNative.PhysicalRestrictionDual

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse Module
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- Zero extension of the genuine physical prefix to the original
coordinate type. This is just a coordinate restriction followed by
extension; it is not a shortened Runge-Kutta tableau. -/
def physicalPrefixMask (cut : Fin s) : (Fin s → K) →ₗ[K] (Fin s → K) :=
  diag (fun i=>if i < cut then 1 else 0)

theorem physicalPrefixMask_apply (cut : Fin s) (v : Fin s → K) (i : Fin s) :
    physicalPrefixMask cut v i=(if i < cut then v i else 0) := by
  by_cases earlier : i < cut <;> simp [physicalPrefixMask,diag_apply,earlier]

theorem physicalPrefixMask_comp_restrict (cut : Fin s) :
    (restrictStageColumns (K:=K) (Finset.Iio cut)).comp (physicalPrefixMask cut)=
      restrictStageColumns (Finset.Iio cut) := by
  apply LinearMap.ext
  intro v
  funext i
  change physicalPrefixMask cut v i.val=v i.val
  rw [physicalPrefixMask_apply,ite_eq_left (Finset.mem_Iio.mp i.property)]

/-- Zero-extension costs no dimension of an arbitrary original
subspace after it is genuinely restricted to the prefix. -/
theorem physicalPrefixMask_finrank (cut : Fin s) (U : Submodule K (Fin s → K)) :
    finrank K (U.map (physicalPrefixMask cut))=
      finrank K (U.map (restrictStageColumns (Finset.Iio cut))) := by
  let R := restrictStageColumns (K:=K) (Finset.Iio cut)
  let E := U.map (physicalPrefixMask cut)
  let J := R.domRestrict E
  have inj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v zero
    apply Subtype.ext
    ext i
    by_cases early : i < cut
    · let j : Finset.Iio cut := ⟨i,Finset.mem_Iio.mpr early⟩
      have value := congrFun zero j
      exact value
    · obtain ⟨w,_,read⟩ := v.property
      change (v:Fin s → K) i=0
      rw [←read,physicalPrefixMask_apply,ite_eq_right early]
  have rank := LinearMap.finrank_range_of_inj inj
  change finrank K (R.domRestrict (U.map (physicalPrefixMask cut))).range=
      finrank K (U.map (physicalPrefixMask cut)) at rank
  rw [LinearMap.range_domRestrict,←Submodule.map_comp,physicalPrefixMask_comp_restrict] at rank
  exact rank.symm

theorem physicalPrefixMask_full_rank (cut : Fin s) :
    finrank K (LinearMap.range (physicalPrefixMask (K:=K) cut))=cut.val := by
  let R := restrictStageColumns (K:=K) (Finset.Iio cut)
  have all : Function.Surjective R := by
    intro v
    classical
    refine ⟨fun j=>if h : j∈Finset.Iio cut then v ⟨j,h⟩ else 0,?_⟩
    ext j
    change (if h : j.val∈Finset.Iio cut then v ⟨j.val,h⟩ else 0)=v j
    exact dite_eq_left j.property
  have rank := physicalPrefixMask_finrank cut (⊤ : Submodule K (Fin s → K))
  rw [Submodule.map_top,Submodule.map_top,LinearMap.range_eq_top.mpr all,
    finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Fin.card_Iio] at rank
  exact rank

/-- The zero-extension mask commutes with a literal numerical
clock. A stable original core stays stable after old-prefix restriction. -/
theorem physicalPrefixMask_preserves_clock_stable (cut : Fin s)
    {c : Fin s → K} {U : Submodule K (Fin s → K)} (stable : U.map (diag c)≤U) :
    (U.map (physicalPrefixMask cut)).map (diag c)≤U.map (physicalPrefixMask cut) := by
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  refine ⟨diag c v,stable (Submodule.mem_map_of_mem hv),?_⟩
  ext i
  by_cases early : i < cut <;> simp [physicalPrefixMask_apply,diag_apply,early]

#print axioms physicalPrefixMask_finrank
#print axioms physicalPrefixMask_full_rank
#print axioms physicalPrefixMask_preserves_clock_stable

end
end RKResearch.Certified.Graded
end
