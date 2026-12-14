module

public import AuditSDIRK8PhysicalClipping
public import RKCert.ReviewedNative.LagrangeNodalCorrection
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The eight low moments are specializations of one Lagrange read.
This client keeps actual nodal loading and separation as explicit premises. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open Polynomial RKResearch.Certified.LagrangeNodalCorrection
open scoped Polynomial BigOperators

noncomputable def normalizedClockMoment {K : Type*} [Field K] (z : K) : K[X] →ₗ[K] K :=
  ∑ i : Fin 10, (z^i.val / ((i.val+1 : ℕ) : K)) • Polynomial.lcoeff K i.val

private theorem normalizedClockMoment_pow {K : Type*} [Field K] (z : K) (j : ℕ) (hj : j < 10) :
    normalizedClockMoment z (X^j) = z^j / ((j+1 : ℕ) : K) := by
  let a : Fin 10 := ⟨j,hj⟩
  simp only [normalizedClockMoment, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single a]
  · simp [a]
  · intro i _ hi
    have hne : i.val ≠ j := fun h => hi (Fin.ext h)
    simp [hne]
  · simp

noncomputable def affineWeightPatch {K : Type*} [Field K] (z l : K) : K[X] :=
  C l * (X - C (z/2))

private theorem affineWeightPatch_degree {K : Type*} [Field K] (z l : K) :
    (affineWeightPatch z l).natDegree ≤ 1 := by
  have hx : (X - C (z/2) : K[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact natDegree_mul_le.trans (by simpa only [natDegree_C, zero_add] using hx)

private theorem smallDegree {K : Type*} [Field K] {p : K[X]} (h : p.natDegree ≤ 8) :
    p.degree < ((Finset.univ : Finset (Fin 10)).card : WithBot ℕ) ∧
      p.coeff ((Finset.univ : Finset (Fin 10)).card-1) = 0 := by
  simp only [Finset.card_univ, Fintype.card_fin]
  exact ⟨(degree_le_of_natDegree_le h).trans_lt (WithBot.coe_lt_coe.mpr (by decide)),
    coeff_eq_zero_of_natDegree_lt (by omega)⟩

private theorem moments_from_reads {K : Type*} [Field K]
    (x b g : Fin 10 → K) (z l : K) (p : K[X]) (hp : p.natDegree ≤ 3)
    (distinct : Function.Injective x)
    (weight_read : ∀ i, b i =
      (normalizedClockMoment z (Lagrange.nodal (Finset.univ.erase i) x) +
        (affineWeightPatch z l).eval (x i)) * Lagrange.nodalWeight Finset.univ x i)
    (defect_read : ∀ i, b i*g i = p.eval (x i) * Lagrange.nodalWeight Finset.univ x i) :
    (∀ j : ℕ, j ≤ 7 → (∑ i, b i * x i ^ j) = z^j / ((j+1 : ℕ) : K)) ∧
      ∀ j : ℕ, j ≤ 5 → (∑ i, b i * g i * x i ^ j) = 0 := by
  constructor
  · intro j hj
    have hX : (X^j : K[X]).natDegree ≤ j := natDegree_X_pow_le j
    have ha := (smallDegree (hX.trans (by omega))).1
    have hm : ((X^j : K[X])*affineWeightPatch z l).natDegree ≤ 8 :=
      natDegree_mul_le.trans ((Nat.add_le_add hX (affineWeightPatch_degree z l)).trans (by omega))
    obtain ⟨hprod, htop⟩ := smallDegree hm
    have hread := read_eq_add_top_coeff Finset.univ x distinct.injOn
      (normalizedClockMoment z) (X^j) (affineWeightPatch z l) ha hprod
    simpa only [eval_pow, eval_X, weight_read, htop, add_zero,
      normalizedClockMoment_pow z j (by omega : j < 10)] using hread
  · intro j hj
    have hX : (X^j : K[X]).natDegree ≤ j := natDegree_X_pow_le j
    have ha := (smallDegree (hX.trans (by omega))).1
    have hm : ((X^j : K[X])*p).natDegree ≤ 8 :=
      natDegree_mul_le.trans ((Nat.add_le_add hX hp).trans (by omega))
    obtain ⟨hprod, htop⟩ := smallDegree hm
    have hread := read_eq_add_top_coeff Finset.univ x distinct.injOn
      (0 : K[X] →ₗ[K] K) (X^j) p ha hprod
    simpa only [eval_pow, eval_X, defect_read, htop, LinearMap.zero_apply, zero_add] using hread

/-- The selected normalized clock, actual output weight, and actual defect
are read directly. Only separation and the two nodal-load equations remain
to be supplied by the literal constructor. -/
theorem eval_selected_moments_of_nodal_reads {K : Type*} [Field K]
    (y : K) (p : K[X]) (hp : p.natDegree ≤ 3) :
    let x (i : Fin 10) := qEval (vecAt clocks i.val) y
    let b (i : Fin 10) := qEval (rawWeightOf tableau i) y
    let g (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
    let v := qEval z y
    Function.Injective x →
    (∀ i, b i = (normalizedClockMoment v (Lagrange.nodal (Finset.univ.erase i) x) +
        (affineWeightPatch v (qEval lambdaSeed y)).eval (x i)) * Lagrange.nodalWeight Finset.univ x i) →
    (∀ i, b i*g i = p.eval (x i) * Lagrange.nodalWeight Finset.univ x i) →
    (∀ j : ℕ, j ≤ 7 → (∑ i, b i * x i ^ j) = v^j / ((j+1 : ℕ) : K)) ∧
      ∀ j : ℕ, j ≤ 5 → (∑ i, b i * g i * x i ^ j) = 0 :=
  moments_from_reads (fun i => qEval (vecAt clocks i.val) y)
    (fun i => qEval (rawWeightOf tableau i) y)
    (fun i => qEval (vecAt selectedDefect i.val) y)
    (qEval z y) (qEval lambdaSeed y) p hp

end RKResearch.Certified.SDIRK8ACWordWitness
