module
public import RKCert.ReviewedNative.IntegerNewtonUniversal
public import RKCert.ReviewedNative.PrefixLocalization

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonQuotient
open RKResearch FiniteRootedTree PrefixRowModule PrefixLocalization FiniteFieldPrefixCodes SignatureHeightModel
open IntegerNewtonTree IntegerNewtonUniversal
open scoped Matrix Classical BigOperators FiniteRootedTree
noncomputable section

variable (p : ℕ) {L : Type*} [CommRing L]
local notation "q" => Ordinary.gridSize (p+1)
local notation "hq" => Ordinary.gridSize_large (p+1)
local notation "T" => T' p
local instance : Fintype T := Fintype.ofFinite _

/-- Every quotient of the integers inherits the same literal integral
universal tableau, with no primality or factorial-unit requirement. -/
theorem feasible_eq_quotient_canonical (f : ℤ→+*L) (hf : Function.Surjective f) :
    feasible L (p+1)=(outputMap ((A p).map f) (p+1)).range := by
  apply le_antisymm
  · intro y hy
    obtain ⟨z,hz,hy'⟩ := mapPrefix_surjective f hf y hy
    obtain ⟨x,hx⟩ := (feasible_eq_canonical p (p+1) le_rfl) ▸ hz
    refine ⟨f ∘ x,?_⟩
    change outputPrefix ((A p).map f) (f ∘ x) (p+1)=y
    rw [←mapPrefix_output,show outputPrefix (A p) x (p+1)=z from hx,hy']
  · rintro _ ⟨x,rfl⟩
    exact outputPrefix_mem ((A p).map f) x (p+1)

/-- In the quotient the transformed output coefficients still span all
feasible outputs, even if some symmetry ideals vanish or are nonfree. -/
theorem quotient_transformed_iff (f : ℤ→+*L) (hf : Function.Surjective f)
    (y : Prefix L (p+1)) :
    y ∈ feasible L (p+1) ↔
      ∃ x : T→L, ∀ t,y t=∑ i,x i * f (B p i (c p t.val)) := by
  classical
  constructor
  · intro hy
    obtain ⟨z,hz,hy'⟩ := mapPrefix_surjective f hf y hy
    obtain ⟨x,hx⟩ := (feasible_eq_transformed p (p+1) le_rfl) ▸ hz
    refine ⟨f∘x,fun t=>?_⟩
    rw [←hy',mapPrefix,←hx]
    change f (∑ j,x j * B p j (c p t.val)) = _
    simp [map_sum,map_mul]
  · rintro ⟨x,hx⟩
    choose z hz using fun i=>hf (x i)
    have hm := mapPrefix_mem f (transformedOutput_mem p (p+1) le_rfl z)
    convert hm using 1
    funext t
    rw [hx t]
    change _ = f (∑ j,z j * B p j (c p t.val))
    simp [map_sum,map_mul,hz]

end
end RKResearch.Certified.IntegerNewtonQuotient
