module

public import AuditSDIRK8LegacyReciprocals
import Init.Data.Array.Lemmas
import Init.Data.List.ToArray
import Mathlib.Algebra.BigOperators.Ring.List
import Lean.Elab.Tactic.Omega

public section

/-! Position reads of the actual denominator-factor list used by tableau.
The only field hypothesis is a root of its existing integer selector. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.LegacyInverse

open ConstructorInternal (allFactors factorHeads vec vecAt ell deltaNumerator suffixes groupFactors)
open IntegerPolyRootReplay.RationalResidue

local notation "HeadFactors" => Array.toList (Prod.fst factorHeads) ++ Array.toList (Prod.snd factorHeads)
local notation "Factors" => allFactors (Prod.fst factorHeads) (Prod.snd factorHeads)
local notation "Recips" => List.toArray (groupFactors (Prod.snd (suffixes Factors)) groupInverse)

private theorem head_sizes : factorHeads.1.size = 5 ∧ factorHeads.2.size = 5 := by
  constructor <;>
    simp only [factorHeads, vec, List.size_toArray, List.length_map, List.length_range]

private theorem head_length : (HeadFactors).length = 10 := by
  simp only [List.length_append, Array.length_toList, head_sizes.1, head_sizes.2]

theorem constructor_factor_count : (Factors).length = 12 := by
  change (HeadFactors ++ [ell, deltaNumerator]).length = 12
  rw [List.length_append, head_length]; rfl

theorem constructor_factor_D (i : Fin 5) :
    (Factors).getD i.val [] = vecAt factorHeads.1 i.val := by
  have hD : i.val < factorHeads.1.toList.length := by
    simpa only [Array.length_toList, head_sizes.1] using i.isLt
  have hH : i.val < (HeadFactors).length := by
    rw [head_length]
    have hi := i.isLt
    omega
  change (HeadFactors ++ [ell, deltaNumerator]).getD i.val [] = _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (l₂ := [ell, deltaNumerator]) hH,
    List.getElem?_append_left (l₂ := factorHeads.2.toList) hD, Array.getElem?_toList, vecAt, Array.getD_eq_getD_getElem?]

theorem constructor_factor_L (i : Fin 5) :
    (Factors).getD (5+i.val) [] = vecAt factorHeads.2 i.val := by
  have hH : 5+i.val < (HeadFactors).length := by
    rw [head_length]
    have hi := i.isLt
    omega
  have hD : factorHeads.1.toList.length ≤ 5+i.val := by
    rw [Array.length_toList, head_sizes.1]
    omega
  change (HeadFactors ++ [ell, deltaNumerator]).getD (5+i.val) [] = _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (l₂ := [ell, deltaNumerator]) hH,
    List.getElem?_append_right (l₂ := factorHeads.2.toList) hD, Array.length_toList, head_sizes.1, Nat.add_sub_cancel_left,
    Array.getElem?_toList, vecAt, Array.getD_eq_getD_getElem?]

/-- Positions ten and eleven are the legacy ell and delta factors, in that order. -/
theorem constructor_factor_tail (i : Fin 2) :
    (Factors).getD (10+i.val) [] = ([ell, deltaNumerator] : List QP).getD i.val [] := by
  have hH : (HeadFactors).length ≤ 10+i.val := by rw [head_length]; omega
  change (HeadFactors ++ [ell, deltaNumerator]).getD (10+i.val) [] = _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (l₂ := [ell, deltaNumerator]) hH,
    head_length, Nat.add_sub_cancel_left]

/-- This uses exactly the already certified running reciprocal and its
actual factor slot. No new residue computation or Bool guard is involved. -/
theorem eval_constructor_slot_mul {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 12) :
    qEval (vecAt Recips i.val) y * qEval ((Factors).getD i.val []) y = 1 := by
  have hi : i.val < (Factors).length := by simpa only [constructor_factor_count] using i.isLt
  have hm : (Factors).getD i.val [] ∈ Factors := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hp := eval_guardProduct_mul_groupInverse root
  change qEval (prodQ P 28 Factors) y * qEval groupInverse y = 1 at hp
  rw [eval_prodQ root] at hp
  have hn : qEval ((Factors).getD i.val []) y ≠ 0 := by
    intro hz
    have hmem : 0 ∈ (Factors).map (fun f => qEval f y) :=
      List.mem_map.mpr ⟨(Factors).getD i.val [], hm, hz⟩
    rw [List.prod_eq_zero hmem, zero_mul] at hp
    exact zero_ne_one hp
  have hr : qEval (vecAt Recips i.val) y = (qEval ((Factors).getD i.val []) y)⁻¹ :=
    eval_constructor_reciprocal_at root i.val
  rw [hr]
  exact inv_mul_cancel₀ hn

end RKResearch.Certified.SDIRK8ACWordWitness.LegacyInverse
