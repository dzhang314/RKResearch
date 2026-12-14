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

private theorem volterra_acWordSpace (h : HasACWordOrder p A b) (j : ℕ) (paid : j+2 ≤ p) :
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

private theorem nonsingular_acWord_rank_step (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) (j q : ℕ)
    (grade : q ≤ j+2) (paid : q+j+3 ≤ p) :
    q+1+finrank K (acWordSpace A j) ≤ finrank K (acWordSpace A (j+2)) := by
  exact nonsingular_rank_step_of_separation ha hn (q:=q)
    (volterra_acWordSpace h j (by omega))
    (coeff_separated_acWord_paid h (q:=q) (j:=j+2) (by omega) (by omega))
    (acWordMidpoint_le_wordSpace A grade)

private theorem nonsingular_acWord_rank_base (h : HasACWordOrder p A b) {a q : ℕ}
    (grade : q ≤ a) (paid : q+a+1 ≤ p) : q+1 ≤ finrank K (acWordSpace A a) := by
  have count := finrank_range_sup_eq_of_separation (coeffEval A q) (acWordZeroSpace A a)
    (coeff_separated_acWord_paid h (q := q) (j := a) (by omega) paid)
  have upper := Submodule.finrank_mono (acWordMidpoint_le_wordSpace A grade)
  omega

private theorem acWord_parityCensus_le_finrank (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) :
    ∀ a, a+1 ≤ p → parityCensus p a ≤ finrank K (acWordSpace A a)
  | 0, hp => nonsingular_acWord_rank_base h (q := 0) (by decide) hp
  | 1, hp => nonsingular_acWord_rank_base h (Nat.min_le_left ..) (by omega)
  | a+2, hp => by
    have ih := acWord_parityCensus_le_finrank h ha hn a (by omega)
    let q := min (a+2) (p-1-(a+2))
    have step := nonsingular_acWord_rank_step h ha hn a q
      (Nat.min_le_left ..) (by dsimp [q]; omega)
    change q+1+parityCensus p a ≤ _
    omega

/-- The existing nonsingular parity floor needs only the A,C word equations. -/
theorem HasACWordOrder.nonsingular_stageFloor_field (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) (hp : 0 < p) :
    nonsingularStageFloor p ≤ s := by
  have count (a : ℕ) (paid : a+1 ≤ p) : parityCensus p a ≤ s := by
    have z := (acWord_parityCensus_le_finrank h ha hn a paid).trans (Submodule.finrank_le _)
    simpa only [Module.finrank_fin_fun] using z
  exact max_le (count _ (by omega)) (count _ (by omega))

end Field

section UnitDiagonal

variable {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

/-- Unit diagonal entries survive passage to a maximal residue field. -/
theorem HasACWordOrder.nonsingular_stageFloor (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hu : ∀ i, IsUnit (A i i)) (hp : 0 < p) :
    nonsingularStageFloor p ≤ s := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  exact (h.map f).nonsingular_stageFloor_field (ha.map f)
    (fun i => ((hu i).map f).ne_zero) hp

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
