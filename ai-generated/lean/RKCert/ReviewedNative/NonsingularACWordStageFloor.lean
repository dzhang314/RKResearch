module

public import RKCert.ReviewedNative.ACWordDIRKUniform
public import RKCert.ReviewedNative.NonsingularDIRKStageFloor
import Lean.Elab.Tactic.Omega

public section

/-! # The nonsingular stage floor requires only A,C word order

The existing order-free commutator identity uses only clock and primitive
extensions. Its image of the word space two grades earlier is therefore
annihilated by the paid word probes, independently of nonlinear tree order.
-/

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree Module
open scoped FiniteRootedTree Matrix

section Ring

variable {ι R : Type*} [Fintype ι] [CommRing R]
variable {A : Matrix ι ι R} {b : ι → R} {p : ℕ}

/-- The Volterra image of the actual word columns consists of two-grade-later
word defects. This local inclusion also feeds both complementary filtrations. -/
theorem volterra_acWordSpace (h : HasACWordOrder p A b) (j : ℕ) (paid : j+2 ≤ p) :
    acWordSpace A j ≤ (acWordZeroSpace A (j+2)).comap (volterra A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, hj, rfl⟩
  exact volterra_Φ_mem_of_extensions (A:=A) (P:=ACWordTree) (j:=j)
    (Z:=acWordZeroSpace A (j+2)) (t:=t) ACWordTree.primitive ACWordTree.clock
    (fun {u v} hu hv he size => Submodule.subset_span ⟨u,v,hu,hv,he,size,rfl⟩)
    ht hj (IsUnit.of_mul_eq_one _ (h t ht (by omega)))
    (h.hasQuadratureOrder.isUnit (n := (t.order : ℕ)+1) (by omega) (by omega))

end Ring

section Field

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem acWord_rank_step_of_volterra_nullity (h : HasACWordOrder p A b)
    {z : ℕ} (kernel : finrank K (volterra A).ker ≤ z) (j q : ℕ)
    (grade : q ≤ j+2) (paid : q+j+3 ≤ p) :
    q+1+(finrank K (acWordSpace A j)-z) ≤ finrank K (acWordSpace A (j+2)) :=
  volterra_rank_step_of_separation kernel (q:=q)
    (volterra_acWordSpace h j (by omega))
    (coeff_separated_acWord_paid h (q:=q) (j:=j+2) (by omega) (by omega))
    (acWordMidpoint_le_wordSpace A grade)

private theorem nonsingular_acWord_rank_base (h : HasACWordOrder p A b) {a q : ℕ}
    (grade : q ≤ a) (paid : q+a+1 ≤ p) : q+1 ≤ finrank K (acWordSpace A a) := by
  have count := finrank_range_sup_eq_of_separation (coeffEval A q) (acWordZeroSpace A a)
    (coeff_separated_acWord_paid h (q := q) (j := a) (by omega) paid)
  have upper := Submodule.finrank_mono (acWordMidpoint_le_wordSpace A grade)
  omega

private theorem acWord_localNullityCensus_le_finrank (h : HasACWordOrder p A b)
    {z : ℕ} (kernel : finrank K (volterra A).ker ≤ z) :
    ∀ a, a+1 ≤ p → localNullityCensus p z a ≤ finrank K (acWordSpace A a)
  | 0, hp => nonsingular_acWord_rank_base h (q := 0) (by decide) hp
  | 1, hp => nonsingular_acWord_rank_base h (Nat.min_le_left ..) (by omega)
  | a+2, hp => by
    have ih := acWord_localNullityCensus_le_finrank h kernel a (by omega)
    let q := min (a+2) (p-1-(a+2))
    have step := acWord_rank_step_of_volterra_nullity h kernel a q
      (Nat.min_le_left ..) (by dsimp [q]; omega)
    change q+1+(localNullityCensus p z a-z) ≤ _
    omega

/-- An actual kernel bound gives the sharper clipped, recentered
parity floor using only the A,C word equations. -/
theorem HasACWordOrder.stageFloor_of_volterra_nullity (h : HasACWordOrder p A b)
    {z : ℕ} (kernel : finrank K (volterra A).ker ≤ z) (hp : 0 < p) :
    localNullityCutFloor p z ≤ s := by
  apply localNullityCutFloor_of_census hp
  intro a paid
  have count := (acWord_localNullityCensus_le_finrank h kernel a paid).trans (Submodule.finrank_le _)
  simpa only [Module.finrank_fin_fun] using count

/-- Every lost Volterra direction in a lower triangular tableau
is charged to a physical zero diagonal. -/
theorem HasACWordOrder.zero_diagonal_stageFloor_field (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) {z : ℕ}
    (budget : (zeroDiagonalSites A Finset.univ).card ≤ z) (hp : 0 < p) :
    localNullityCutFloor p z ≤ s :=
  h.stageFloor_of_volterra_nullity ((volterra_finrank_ker_le_zeroDiagonalSites ha).trans budget) hp

/-- The existing nonsingular parity floor needs only the A,C word equations. -/
theorem HasACWordOrder.nonsingular_stageFloor_field (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) (hp : 0 < p) :
    nonsingularStageFloor p ≤ s := by
  have hk : finrank K (volterra A).ker ≤ 0 := by
    rw [LinearMap.ker_eq_bot.mpr (volterra_injective ha hn),finrank_bot]
  simpa only [localNullityCutFloor_zero hp] using h.stageFloor_of_volterra_nullity hk hp

end Field

section UnitDiagonal

universe u

variable {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

/-- Keep the residue map available so that additional physical
hypotheses can be transported into the same counted field. -/
theorem HasACWordOrder.of_field_images_of_unit_diagonal_off (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (units : ∀ i ∉ S, IsUnit (A i i)) {C : Prop}
    (fieldProof : ∀ (K : Type u) [Field K] (f : R →+* K),
      HasACWordOrder p (A.map f) (f ∘ b) → (A.map f).IsLowerTriangular →
      (zeroDiagonalSites (A.map f) Finset.univ).card ≤ S.card → C) : C := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  apply fieldProof (R ⧸ I) f (h.map f) (ha.map f)
  apply Finset.card_le_card
  intro i hi
  by_contra outside
  exact ((units i outside).map f).ne_zero (mem_zeroDiagonalSites_iff.mp hi).2

/-- Use the same maximal residue field for the word equations, triangle and
exceptional diagonal count. Units outside S do not become zero there. -/
theorem HasACWordOrder.of_fields_of_unit_diagonal_off (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (units : ∀ i ∉ S, IsUnit (A i i)) {C : Prop}
    (fieldProof : ∀ (K : Type u) [Field K] (T : Matrix (Fin s) (Fin s) K) (w : Fin s → K),
      HasACWordOrder p T w → T.IsLowerTriangular →
      (zeroDiagonalSites T Finset.univ).card ≤ S.card → C) : C :=
  h.of_field_images_of_unit_diagonal_off ha S units
    (fun K _ f => fieldProof K (A.map f) (f ∘ b))

/-- Over a ring, an exceptional set of possibly nonunit diagonal
coordinates still pays the same floor, by residue-field descent. -/
theorem HasACWordOrder.stageFloor_of_unit_diagonal_off (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (units : ∀ i ∉ S, IsUnit (A i i)) (hp : 0 < p) :
    localNullityCutFloor p S.card ≤ s :=
  h.of_fields_of_unit_diagonal_off ha S units
    (fun _ _ _ _ order tri cap => order.zero_diagonal_stageFloor_field tri cap hp)

/-- Unit diagonal entries survive passage to a maximal residue field. -/
theorem HasACWordOrder.nonsingular_stageFloor (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hu : ∀ i, IsUnit (A i i)) (hp : 0 < p) :
    nonsingularStageFloor p ≤ s := by
  simpa only [Finset.card_empty,localNullityCutFloor_zero hp] using
    h.stageFloor_of_unit_diagonal_off ha ∅ (fun i _ => hu i) hp

/-- Word order eight needs at least ten stages with unit diagonal. -/
theorem HasACWordOrder.nonsingular_order_eight_stages (h : HasACWordOrder 8 A b)
    (ha : A.IsLowerTriangular) (hu : ∀ i, IsUnit (A i i)) : 10 ≤ s :=
  h.nonsingular_stageFloor ha hu (by decide)

/-- Word order nine needs at least thirteen stages with unit diagonal. -/
theorem HasACWordOrder.nonsingular_order_nine_stages (h : HasACWordOrder 9 A b)
    (ha : A.IsLowerTriangular) (hu : ∀ i, IsUnit (A i i)) : 13 ≤ s :=
  h.nonsingular_stageFloor ha hu (by decide)

end UnitDiagonal
end RKResearch.Certified.Graded
