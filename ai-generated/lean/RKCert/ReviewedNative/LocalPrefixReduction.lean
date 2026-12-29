module
public import RKCert.ReviewedNative.IdealPrefixReduction
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section
namespace RKResearch.Certified.LocalPrefixReduction
open RKResearch FiniteRootedTree PrefixRowModule PrefixBatch Module IsLocalRing
open scoped Matrix Classical BigOperators
noncomputable section
variable {R : Type*} [CommRing R] [IsLocalRing R]

abbrev K (R : Type*) [CommRing R] [IsLocalRing R] := R ⧸ maximalIdeal R
abbrev Q (R : Type*) [CommRing R] [IsLocalRing R] (M : Type*) [AddCommGroup M] [Module R M] :=
  IdealPrefixReduction.Q (maximalIdeal R) M

noncomputable local instance : Field (K R) := Ideal.Quotient.field _

section Modules
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def reduce : M →ₗ[R] Q R M := IdealPrefixReduction.reduce (maximalIdeal R)

theorem reduce_surjective : Function.Surjective (reduce (R:=R) (M:=M)) :=
  IdealPrefixReduction.reduce_surjective (maximalIdeal R)

/-- Span in the residue-field quotient agrees with scalar-restricted
span there. In particular Nakayama detects generators before
coefficientwise reduction into any ambient representation. -/
theorem span_reduce_iff [Module.Finite R M] (S : Set M) :
    Submodule.span (K R) (reduce (R:=R) '' S) = ⊤ ↔ Submodule.span R S = ⊤ := by
  have h := IdealPrefixReduction.span_reduce_iff (maximalIdeal R) S
  change Submodule.span (K R) (reduce (R:=R) '' S) = ⊤ ↔ _ at h
  rw [h]
  constructor
  · intro hs
    have hm : maximalIdeal R ≤ (⊥ : Ideal R).jacobson :=
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    apply top_unique
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hm
    rw [top_le_iff]
    exact hs
  · intro hs
    rw [hs,top_sup_eq]

instance quotient_finite [Module.Finite R M] : Module.Finite (K R) (Q R M) :=
  Module.Finite.of_restrictScalars_finite R (K R) (Q R M)

/-- A linear map descends to the intrinsic residue modules. -/
def descended (f : M →ₗ[R] N) : Q R M →ₗ[K R] Q R N :=
  IdealPrefixReduction.descended (maximalIdeal R) f

theorem descended_reduce (f : M →ₗ[R] N) (v : M) :
    descended f (reduce v) = reduce (f v) := rfl

theorem descended_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Surjective (descended f) := by
  intro y
  obtain ⟨v,rfl⟩ := reduce_surjective (M:=N) y
  obtain ⟨u,rfl⟩ := hf v
  exact ⟨reduce u,rfl⟩

end Modules

def restrictFeasible (p : ℕ) : feasible R (p+1) →ₗ[R] feasible R p :=
  IdealPrefixReduction.restrictFeasible p

theorem restrictFeasible_surjective (p : ℕ) : Function.Surjective (restrictFeasible (R:=R) p) :=
  IdealPrefixReduction.restrictFeasible_surjective p

abbrev PrefixReduction (p : ℕ) := Q R (feasible R p)

/-- Restriction of intrinsic residue modules is surjective; it is
not coordinatewise reduction of raw tree assignments. -/
theorem prefix_reduction_surjective (p : ℕ) :
    Function.Surjective (descended (restrictFeasible (R:=R) p)) :=
  descended_surjective _ (restrictFeasible_surjective p)

end
end RKResearch.Certified.LocalPrefixReduction
