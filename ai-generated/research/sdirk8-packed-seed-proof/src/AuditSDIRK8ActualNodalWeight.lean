module

public import AuditSDIRK8NodalWeightFactor
public import AuditSDIRK8ClockDistinct
public import AuditSDIRK8ReflectionMoments
import all AuditSDIRK8NodalWeightFactor
import all AuditSDIRK8BarycentricLowMoments
import all AuditSDIRK8RowWeight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

public section

/-! Literal output weights of the ten-stage tableau in nodal coordinates.
The two reflected minus signs cancel. No new residue arithmetic is used. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (allFactors clocks factorHeads headIndex qmul vecAt z)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue
open IntegerGuard (weightDen weightNum)
open scoped BigOperators

private def headStage (i : Fin 5) : Fin 10 := ⟨i.val, i.isLt.trans (by decide)⟩

private theorem head_weight_fraction {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    qEval (rawWeightOf tableau (headStage i)) y =
      qEval (fractions weightDen (weightNum i.val)) y *
        (qEval (vecAt factorHeads.1 i.val) y)⁻¹ := by
  have hindex : headIndex (headStage i).val = i.val := by
    change headIndex i.val = i.val
    rw [headIndex, ite_eq_left i.isLt]
  have hrec := LegacyInverse.eval_constructor_reciprocal_at root i.val
  change qEval (vecAt runningRecips i.val) y =
    (qEval ((allFactors factorHeads.1 factorHeads.2).getD i.val []) y)⁻¹ at hrec
  rw [LegacyInverse.constructor_factor_D i] at hrec
  rw [raw_weight_read, hindex, qmul, eval_mulQ root, hrec,
    LegacyRead.eval_legacy_L_eq_weightNum_fraction root i]

/-- The legacy slot uses the unscaled nodal derivative directly. The separate
integer diffNum slot is this derivative multiplied by D^9. -/
theorem eval_legacy_D_eq_nodalEval {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    let k : Fin 10 := ⟨i.val, i.isLt.trans (by decide)⟩
    let x (j : Fin 10) := qEval (vecAt clocks j.val) y
    qEval (vecAt factorHeads.1 i.val) y = (Lagrange.nodal (Finset.univ.erase k) x).eval (x k) := by
  dsimp only
  rw [LegacyRead.eval_legacy_D_eq_clock_product root i, Lagrange.eval_nodal]
  exact prod_range_erase (headStage i) (fun j => qEval (vecAt clocks i.val) y -
    qEval (vecAt clocks j) y)

private theorem nodalWeight_rev {K : Type*} [Field K] (x : Fin 10 → K) (v : K)
    (reflect : ∀ i, x i.rev = v-x i) (i : Fin 10) :
    Lagrange.nodalWeight Finset.univ x i.rev = -Lagrange.nodalWeight Finset.univ x i := by
  unfold Lagrange.nodalWeight
  calc
    _ = ∏ j ∈ (Finset.univ.erase i), -((x i-x j)⁻¹) := by
      symm
      refine Finset.prod_equiv Fin.revPerm ?_ ?_
      · intro j
        change j ∈ Finset.univ.erase i ↔ j.rev ∈ Finset.univ.erase i.rev
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact not_congr ⟨congrArg Fin.rev, fun h => by simpa only [Fin.rev_rev] using congrArg Fin.rev h⟩
      · intro j _
        change -((x i-x j)⁻¹) = (x i.rev-x j.rev)⁻¹
        rw [reflect i, reflect j, sub_sub_sub_cancel_left, ← neg_sub (x i) (x j), inv_neg]
    _ = _ := by
      rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, show (-1 : K)^(10-1) = -1 by norm_num, neg_one_mul]

/-- The constructor's actual b, with the affine perturbation of the
normalized nodal quadrature weights exposed on every physical stage. -/
theorem eval_selected_nodal_weight_read {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    let x (i : Fin 10) := qEval (vecAt clocks i.val) y
    let v := qEval z y
    ∀ i : Fin 10, qEval (rawWeightOf tableau i) y =
      (normalizedClockMoment v (Lagrange.nodal (Finset.univ.erase i) x) +
        (affineWeightPatch v (qEval lambdaSeed y)).eval (x i)) * Lagrange.nodalWeight Finset.univ x i := by
  dsimp only
  let x (i : Fin 10) := qEval (vecAt clocks i.val) y
  let v := qEval z y
  let b (i : Fin 10) := qEval (rawWeightOf tableau i) y
  let L (i : Fin 10) := normalizedClockMoment v (Lagrange.nodal (Finset.univ.erase i) x) +
    (affineWeightPatch v (qEval lambdaSeed y)).eval (x i)
  let W := Lagrange.nodalWeight Finset.univ x
  change ∀ i, b i = L i * W i
  have head (i : Fin 5) : b (headStage i) = L (headStage i)*W (headStage i) := by
    have hL : qEval (fractions weightDen (weightNum i.val)) y = L (headStage i) :=
      (LegacyRead.eval_legacy_L_eq_weightNum_fraction root i).symm.trans (eval_legacy_L_nodal_pair root i).1
    have hD : (qEval (vecAt factorHeads.1 i.val) y)⁻¹ = W (headStage i) := by
      change _ = Lagrange.nodalWeight Finset.univ x (headStage i)
      rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
      exact congrArg Inv.inv (eval_legacy_D_eq_nodalEval root i)
    exact (head_weight_fraction root i).trans (congrArg₂ (· * ·) hL hD)
  have tail (i : Fin 5) : b (headStage i).rev = L (headStage i).rev*W (headStage i).rev := by
    have hb : b (headStage i).rev = b (headStage i) :=
      congrArg (fun p : QP => qEval p y) (raw_selected_weight_reflected (headStage i))
    have hpair := eval_legacy_L_nodal_pair root i
    have hl : L (headStage i).rev = -L (headStage i) :=
      hpair.2.symm.trans (congrArg Neg.neg hpair.1)
    have hw : W (headStage i).rev = -W (headStage i) :=
      nodalWeight_rev x v (eval_selected_clock_reflected root) (headStage i)
    rw [hb, head i, hl, hw, neg_mul_neg]
  intro i
  by_cases hi : i.val < 5
  · exact head ⟨i.val, hi⟩
  · let j : Fin 5 := ⟨i.rev.val, by rw [Fin.val_rev]; omega⟩
    have h : (headStage j).rev = i := Fin.rev_rev i
    simpa only [h] using tail j

/-- The actual weights integrate all clock monomials through degree seven. -/
theorem eval_selected_pure_moments {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    let v := qEval z y
    ∀ j : ℕ, j ≤ 7 →
      (∑ i : Fin 10, qEval (rawWeightOf tableau i) y * qEval (vecAt clocks i.val) y ^ j) =
        v^j / ((j+1 : ℕ) : K) :=
  (moments_from_reads (fun i => qEval (vecAt clocks i.val) y)
    (fun i => qEval (rawWeightOf tableau i) y) (fun _ => (0 : K)) (qEval z y)
    (qEval lambdaSeed y) 0 (by simp) (eval_selected_clock_injective root)
    (eval_selected_nodal_weight_read root) (by simp)).1

end RKResearch.Certified.SDIRK8ACWordWitness
