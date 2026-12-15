module

public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing

public section

/-! # A single field image retaining prescribed coefficients -/

namespace RKCert.ReviewedNative

universe u

/-- Quotient by a prime disjoint from the prescribed multiplicative set,
then pass to its fraction field. Every selected element survives together. -/
theorem with_field_avoiding {R : Type u} [CommRing R] {Q : Prop}
    (M : Submonoid R) (dis : Disjoint ((⊥ : Ideal R) : Set R) (M : Set R))
    (action : ∀ (K : Type u) [Field K] (f : R →+* K), (∀ x ∈ M, f x ≠ 0) → Q) : Q := by
  obtain ⟨I, hI, _, avoids⟩ := (⊥ : Ideal R).exists_le_prime_disjoint M dis
  let := hI
  let K := FractionRing (R ⧸ I)
  let f : R →+* K := (algebraMap (R ⧸ I) K).comp (Ideal.Quotient.mk I)
  apply action K f
  intro x hx hz
  apply Set.disjoint_left.mp avoids _ hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective (R ⧸ I) K
  simpa [f] using hz

/-- A marker needs to be nonnilpotent, not a unit, to survive in some field. -/
theorem with_nonnilpotent_field {R : Type u} [CommRing R] {Q : Prop} {d : R}
    (live : ¬ IsNilpotent d) (action : ∀ (K : Type u) [Field K] (f : R →+* K), f d ≠ 0 → Q) : Q := by
  let M := Submonoid.powers d
  have dis : Disjoint ((⊥ : Ideal R) : Set R) (M : Set R) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxM
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff x d).mp hxM
    exact live ⟨n, hn.trans ((Submodule.mem_bot R).mp hx)⟩
  exact with_field_avoiding M dis (fun K _ f keeps => action K f (keeps d (Submonoid.mem_powers d)))

end RKCert.ReviewedNative
