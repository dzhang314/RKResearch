module

public import AuditSDIRK8LegacyL
public import AuditSDIRK8FactorSlots
import all AuditSDIRK8LegacyL
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Rev
import Init.Data.List.Erase
import Lean.Elab.Tactic.Omega

public section

/-! Distinctness of the actual physical clocks from the head nodal
denominators. The private legacy imports are used only in opaque proof
bodies; they need not be exported or re-implemented. No order, weight
sign or root isolation is required. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (allFactors clocks factorHeads vecAt z)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval)
open LegacyInverse (constructor_factor_D constructor_factor_L eval_constructor_slot_mul)
open scoped BigOperators

namespace LegacyRead

/-- Read the actual head nodal denominator without any cleared-integer scale. -/
theorem eval_legacy_D_eq_clock_product {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    qEval (vecAt ConstructorInternal.factorHeads.1 i.val) y =
      (((List.range 10).erase i.val).map (fun j =>
        qEval (vecAt ConstructorInternal.clocks i.val) y -
          qEval (vecAt ConstructorInternal.clocks j) y)).prod := by
  rw [legacy_D_slot, eval_legacy_nodal_read root]

end LegacyRead

private theorem factor_ne_zero {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 12) :
    qEval ((allFactors factorHeads.1 factorHeads.2).getD i.val []) y ≠ 0 := by
  intro zero
  have paid := eval_constructor_slot_mul root i
  rw [zero, mul_zero] at paid
  exact zero_ne_one paid

theorem eval_headD_ne_zero {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    qEval (vecAt factorHeads.1 i.val) y ≠ 0 := by
  let k : Fin 12 := ⟨i.val, i.isLt.trans (by decide)⟩
  have h := factor_ne_zero root k
  change qEval ((allFactors factorHeads.1 factorHeads.2).getD i.val []) y ≠ 0 at h
  rw [constructor_factor_D i] at h
  exact h

theorem eval_headL_ne_zero {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    qEval (vecAt factorHeads.2 i.val) y ≠ 0 := by
  let k : Fin 12 := ⟨5+i.val, by have h := i.isLt; omega⟩
  have h := factor_ne_zero root k
  change qEval ((allFactors factorHeads.1 factorHeads.2).getD (5+i.val) []) y ≠ 0 at h
  rw [constructor_factor_L i] at h
  exact h

private theorem head_clock_collision {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i j : Fin 10) (hi : i.val < 5)
    (h : qEval (vecAt clocks i.val) y = qEval (vecAt clocks j.val) y) : i = j := by
  by_cases hij : i = j
  · exact hij
  · let k : Fin 5 := ⟨i.val, hi⟩
    have hji : j.val ≠ i.val := fun e => hij (Fin.ext e.symm)
    have mem : j.val ∈ (List.range 10).erase i.val :=
      (List.mem_erase_of_ne hji).mpr (List.mem_range.mpr j.isLt)
    have mem0 : (0 : K) ∈ (((List.range 10).erase i.val).map (fun t =>
        qEval (vecAt clocks i.val) y - qEval (vecAt clocks t) y)) :=
      List.mem_map.mpr ⟨j.val, mem, sub_eq_zero.mpr h⟩
    have nz := eval_headD_ne_zero root k
    rw [LegacyRead.eval_legacy_D_eq_clock_product root k] at nz
    exact (nz (List.prod_eq_zero mem0)).elim

private theorem tail_clock_reflected {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 10) (hi : ¬ i.val < 5) :
    qEval (vecAt clocks i.rev.val) y = qEval z y - qEval (vecAt clocks i.val) y := by
  let k : Fin 5 := ⟨i.rev.val, by rw [Fin.val_rev]; omega⟩
  have hv : 9-k.val = i.val := by
    change 9-i.rev.val = i.val
    rw [Fin.val_rev]
    have h := i.isLt
    omega
  have h := LegacyRead.legacy_clock_mirror root k
  rw [hv] at h
  change qEval (vecAt clocks i.val) y = qEval z y - qEval (vecAt clocks i.rev.val) y at h
  exact ((congrArg (fun r : K => qEval z y-r) h).trans (sub_sub_cancel _ _)).symm

/-- At every selector root, the ten actual stage clocks are pairwise distinct. -/
theorem eval_selected_clock_injective {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    Function.Injective (fun i : Fin 10 => qEval (vecAt clocks i.val) y) := by
  intro i j h
  change qEval (vecAt clocks i.val) y = qEval (vecAt clocks j.val) y at h
  by_cases hi : i.val < 5
  · exact head_clock_collision root i j hi h
  by_cases hj : j.val < 5
  · exact (head_clock_collision root j i hj h.symm).symm
  have hhead : i.rev.val < 5 := by rw [Fin.val_rev]; omega
  have hm : qEval (vecAt clocks i.rev.val) y = qEval (vecAt clocks j.rev.val) y :=
    (tail_clock_reflected root i hi).trans
      ((congrArg (fun r : K => qEval z y-r) h).trans (tail_clock_reflected root j hj).symm)
  exact Fin.rev_injective (head_clock_collision root i.rev j.rev hhead hm)

/-- The corresponding Lagrange denominator is nonzero at every stage,
not just at one of the five stored head slots. -/
theorem eval_selected_nodal_den_ne_zero {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 10) :
    (∏ j ∈ (Finset.univ.erase i), (qEval (vecAt clocks i.val) y -
      qEval (vecAt clocks j.val) y)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  exact sub_ne_zero.mpr fun h =>
    (Finset.mem_erase.mp hj).1 ((eval_selected_clock_injective root h).symm)

end RKResearch.Certified.SDIRK8ACWordWitness
