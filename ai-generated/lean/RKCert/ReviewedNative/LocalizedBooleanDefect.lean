module
public import RKCert.ReviewedNative.OrderThreeDeterminantIdeal
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section
namespace RKResearch.Certified.OrderThreeDeterminantIdeal
open OrderThreePrefixRing
open scoped Classical
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The Boolean-defect ideal commutes with localization. The only
identity needed is s²(z²-z)= (a²-a)-z(s²-s) when zs=a. -/
theorem defectIdeal_localization (M : Submonoid R) [IsLocalization M S] :
    defectIdeal S=Ideal.map (algebraMap R S) (defectIdeal R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj M z
    let f := algebraMap R S
    have hunit : IsUnit (f (s:R)) := IsLocalization.map_units S s
    have ha : f (a^2-a)∈Ideal.map f (defectIdeal R) := Ideal.mem_map_of_mem f (Ideal.subset_span ⟨a,rfl⟩)
    have hb : f ((s:R)^2-s)∈Ideal.map f (defectIdeal R) := Ideal.mem_map_of_mem f (Ideal.subset_span ⟨(s:R),rfl⟩)
    have he : (f (s:R))^2*(z^2-z)=f (a^2-a)-z*f ((s:R)^2-s) := by
      rw [map_sub,map_pow,map_sub,map_pow,←hs]
      ring
    have hmem : (f (s:R))^2*(z^2-z)∈Ideal.map f (defectIdeal R) := by
      rw [he]
      exact Ideal.sub_mem _ ha (Ideal.mul_mem_left _ _ hb)
    exact ((Ideal.map f (defectIdeal R) : Submodule S S).smul_mem_iff_of_isUnit (hunit.pow 2)).mp hmem
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change (algebraMap R S) (x^2-x)∈defectIdeal S
    rw [map_sub,map_pow]
    exact Ideal.subset_span ⟨(algebraMap R S) x,rfl⟩

end RKResearch.Certified.OrderThreeDeterminantIdeal
