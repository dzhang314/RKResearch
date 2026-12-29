module
public import RKCert.ReviewedNative.PrefixBatch
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section
namespace RKResearch.Certified.LocalPrefixReduction
open RKResearch FiniteRootedTree PrefixRowModule PrefixBatch Module IsLocalRing
open scoped Matrix Classical BigOperators
noncomputable section
variable {R : Type*} [CommRing R] [IsLocalRing R]

abbrev K (R : Type*) [CommRing R] [IsLocalRing R] := R ⧸ maximalIdeal R
abbrev Q (R : Type*) [CommRing R] [IsLocalRing R] (M : Type*) [AddCommGroup M] [Module R M] :=
  M ⧸ (maximalIdeal R • (⊤ : Submodule R M))

noncomputable local instance : Field (K R) := Ideal.Quotient.field _

section Modules
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def reduce : M →ₗ[R] Q R M := (maximalIdeal R • (⊤ : Submodule R M)).mkQ

theorem reduce_surjective : Function.Surjective (reduce (R:=R) (M:=M)) :=
  Submodule.mkQ_surjective _

/-- Span in the residue-field quotient agrees with scalar-restricted
span there. In particular Nakayama detects generators before
coefficientwise reduction into any ambient representation. -/
theorem span_reduce_iff [Module.Finite R M] (S : Set M) :
    Submodule.span (K R) (reduce (R:=R) '' S) = ⊤ ↔ Submodule.span R S = ⊤ := by
  have h := Submodule.restrictScalars_span R (K R) Ideal.Quotient.mk_surjective (reduce (R:=R) '' S)
  constructor
  · intro hs
    rw [hs,Submodule.restrictScalars_top,←Submodule.map_span] at h
    have hm : maximalIdeal R ≤ (⊥ : Ideal R).jacobson :=
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    apply top_unique
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hm
    rw [top_le_iff,sup_comm,←Submodule.map_mkQ_eq_top]
    exact h.symm
  · intro hs
    apply Submodule.restrictScalars_injective R
    rw [h,←Submodule.map_span,hs,Submodule.map_top,LinearMap.range_eq_top.mpr reduce_surjective,
      Submodule.restrictScalars_top]

instance quotient_finite [Module.Finite R M] : Module.Finite (K R) (Q R M) :=
  Module.Finite.of_restrictScalars_finite R (K R) (Q R M)

/-- A linear map descends to the intrinsic residue modules. -/
def descended (f : M →ₗ[R] N) : Q R M →ₗ[K R] Q R N := by
  let g : Q R M →ₗ[R] Q R N := Submodule.liftQ _ (reduce.comp f) (by
    apply Submodule.smul_le.mpr
    intro a ha m hm
    change reduce (f (a • m)) = 0
    rw [map_smul]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.smul_mem_smul ha Submodule.mem_top))
  refine { toFun := g, map_add' := g.map_add, map_smul' := ?_ }
  intro a x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩ := reduce_surjective (M:=M) x
  change g (reduce (b • v)) = (Ideal.Quotient.mk _ b) • g (reduce v)
  change reduce (f (b • v)) = reduce (b • f v)
  rw [map_smul]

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
  ((restrictPrefix (R:=R) p).comp (feasible R (p+1)).subtype).codRestrict _ (fun f => by
    rw [←restrict_feasible p]
    exact ⟨_,f.property,rfl⟩)

theorem restrictFeasible_surjective (p : ℕ) : Function.Surjective (restrictFeasible (R:=R) p) := by
  intro f
  have h : f.val ∈ (feasible R (p+1)).map (restrictPrefix p) := by
    rw [restrict_feasible]; exact f.property
  obtain ⟨g,hg,he⟩ := h
  exact ⟨⟨g,hg⟩,Subtype.ext he⟩

abbrev PrefixReduction (p : ℕ) := Q R (feasible R p)

/-- Restriction of intrinsic residue modules is surjective; it is
not coordinatewise reduction of raw tree assignments. -/
theorem prefix_reduction_surjective (p : ℕ) :
    Function.Surjective (descended (restrictFeasible (R:=R) p)) :=
  descended_surjective _ (restrictFeasible_surjective p)

end
end RKResearch.Certified.LocalPrefixReduction
