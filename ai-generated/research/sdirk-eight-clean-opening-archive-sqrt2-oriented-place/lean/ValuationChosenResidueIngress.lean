module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
namespace RKResearch.Certified.ValuationChosenResidue

/-- Prescribe a residue map on an injected subring, in an arbitrary
ambient field. This lets a chosen place on a known exact centre be
carried to an overfield without an algebraicity hypothesis. -/
theorem exists_domination {D K k : Type*} [CommRing D] [Field K] [Field k]
    (f : D →+* K) (inj : Function.Injective f) (g : D →+* k)
    (surj : Function.Surjective g) :
    ∃ (V : ValuationSubring K) (i : D →+* V) (j : k →+* IsLocalRing.ResidueField V),
      V.subtype.comp i=f ∧ (IsLocalRing.residue V).comp i=j.comp g := by
  let A := f.range
  let e : D ≃+* A := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b eq=>inj (congrArg Subtype.val eq),f.rangeRestrict_surjective⟩
  let h := g.comp e.symm.toRingHom
  let I : Ideal A := RingHom.ker h
  obtain ⟨V,inc,cover⟩ := Ideal.image_subset_nonunits_valuationSubring I (RingHom.ker_ne_top h)
  let i : D →+* V := (Subring.inclusion inc).comp f.rangeRestrict
  let ρ := IsLocalRing.residue V
  have vanish (a : D) (ha : a∈RingHom.ker g) : (ρ.comp i) a=0 := by
    have aa : f.rangeRestrict a∈I := by
      apply RingHom.mem_ker.mpr
      change g (e.symm (e a))=0
      rw [e.symm_apply_apply]
      exact RingHom.mem_ker.mp ha
    have h := cover ⟨f.rangeRestrict a,aa,rfl⟩
    change (i a : K)∈V.nonunits at h
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((ValuationSubring.coe_mem_nonunits_iff (A:=V)).mp h)
  let lift := Ideal.Quotient.lift (RingHom.ker g) (ρ.comp i) vanish
  let j := lift.comp (g.quotientKerEquivOfSurjective surj).symm.toRingHom
  refine ⟨V,i,j,?_,?_⟩
  · ext a
    rfl
  · ext a
    change ρ (i a)=lift ((g.quotientKerEquivOfSurjective surj).symm (g a))
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl

end RKResearch.Certified.ValuationChosenResidue
