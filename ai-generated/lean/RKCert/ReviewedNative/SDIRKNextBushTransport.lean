module

public import RKCert.ReviewedNative.SDIRKInterpolationLayer

@[expose] public section

/-! # Transporting exact ordinary order by a literal next-bush witness -/

namespace RKResearch.Certified.SDIRKNextBushTransport

open TwoDonorDense SDIRKInterpolationLayer
open scoped Matrix

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

/-- Physical clock moments commute with arbitrary base change. -/
theorem clockMoment_map (f : R →+* S) (A : Matrix ι ι R) (b : ι → R) (j : ℕ) :
    (f ∘ b) ⬝ᵥ clocks (A.map f)^j = f (b ⬝ᵥ clocks A^j) := by
  have hclock : clocks (A.map f) = f ∘ clocks A := by
    funext i
    simpa only [clocks, Function.comp_apply, map_comp_one] using (f.map_mulVec A 1 i).symm
  have power : clocks (A.map f)^j = f ∘ (clocks A^j) := by
    funext i
    simp only [hclock, Pi.pow_apply, Function.comp_apply, map_pow]
  rw [power]
  exact (f.map_dotProduct b (clocks A^j)).symm

/-- The cleared next-bush defect is literally minus one after any
base change. Its size is not inverted, even when it is nonunit. -/
theorem cleared_nextBush_map_of_zero_moment (f : R →+* S)
    {A : Matrix ι ι R} {b : ι → R} {p : ℕ} (zero : b ⬝ᵥ clocks A^p = 0) :
    ((p+1 : ℕ) : S) * ((f ∘ b) ⬝ᵥ clocks (A.map f)^p) - 1 = -1 := by
  rw [clockMoment_map, zero, f.map_zero, mul_zero, zero_sub]

/-- The literal next-moment zero, not a bare negated order predicate,
makes exact ordinary order descend even along noninjective maps. -/
theorem exactOrder_map_of_zero_next_moment [Nontrivial S] (f : R →+* S)
    {A : Matrix ι ι R} {b : ι → R} {p : ℕ} (hold : HasOrder p A b)
    (zero : b ⬝ᵥ clocks A^p = 0) :
    HasOrder p (A.map f) (f ∘ b) ∧ ¬HasOrder (p+1) (A.map f) (f ∘ b) := by
  refine ⟨hold.map f, not_hasOrder_succ_of_next_moment_zero ?_⟩
  rw [clockMoment_map, zero, f.map_zero]

end RKResearch.Certified.SDIRKNextBushTransport
