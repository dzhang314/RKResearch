module

public import RKCert.ReviewedNative.NonsingularACWordStageFloor
import Mathlib.RingTheory.Localization.Away.Basic

public section

/-! # The nonsingular word floor at a nonnilpotent diagonal -/

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Module
open scoped FiniteRootedTree Matrix

variable {R : Type*} [CommRing R] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} {γ : R}

/-- A shared nonnilpotent multiple of the diagonal suffices: localizing it
makes each diagonal entry a unit without annihilating the coefficient ring. -/
theorem HasACWordOrder.nonsingular_stageFloor_of_diagonal_dvd_nonnilpotent
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (hdiv : ∀ i, A i i ∣ γ) (hγ : ¬ IsNilpotent γ) (hp : 0 < p) :
    nonsingularStageFloor p ≤ s := by
  let : Nontrivial (Localization.Away γ) :=
    not_subsingleton_iff_nontrivial.mp fun hsub =>
      hγ ((Submonoid.mem_powers_iff 0 γ).mp
        ((IsLocalization.subsingleton_iff (M := Submonoid.powers γ)).mp hsub))
  let f := algebraMap R (Localization.Away γ)
  refine (h.map f).nonsingular_stageFloor (ha.map f) ?_ hp
  intro i
  exact IsLocalization.Away.isUnit_of_dvd γ (hdiv i)

/-- A common diagonal need not be a unit in the original ring. -/
theorem HasACWordOrder.nonsingular_stageFloor_of_common_nonnilpotent
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (hdiag : ∀ i, A i i = γ) (hγ : ¬ IsNilpotent γ) (hp : 0 < p) :
    nonsingularStageFloor p ≤ s :=
  h.nonsingular_stageFloor_of_diagonal_dvd_nonnilpotent ha
    (fun i => (hdiag i).symm ▸ dvd_refl γ) hγ hp

/-- In a reduced coefficient ring every nonzero common diagonal qualifies. -/
theorem HasACWordOrder.nonsingular_stageFloor_of_reduced_common [IsReduced R]
    (h : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (hdiag : ∀ i, A i i = γ) (hγ : γ ≠ 0) (hp : 0 < p) :
    nonsingularStageFloor p ≤ s :=
  h.nonsingular_stageFloor_of_common_nonnilpotent ha hdiag (fun hn => hγ hn.eq_zero) hp

end RKResearch.Certified.Graded
