module

public import AuditSDIRK8OrbitalDenominatorProduct
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessIntegerGuard

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the existing five integer nodal derivatives as the checked orbital
product. Only index lists are reduced here; no new residue is computed. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard

open scoped BigOperators
open IntegerPolyRootReplay IntegerPolyRootReplay.ClearedProduct

private theorem eval_omit {K : Type*} [CommRing K] (y : K) (i : Nat) (js : List Nat) :
    ((js.filterMap (fun j =>
      if i = j then none else some (sub (atClock i) (atClock j)))).map
        (fun p => eval p y)).prod =
      (js.map (fun j =>
        if i = j then 1 else eval (atClock i) y - eval (atClock j) y)).prod := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases h : i = j
    · simp only [List.filterMap_cons, ite_eq_left h, List.map_cons, List.prod_cons, one_mul, ih]
    · simp only [List.filterMap_cons, ite_eq_right h, List.map_cons, List.prod_cons, eval_sub, ih]

private theorem reflected_row {K : Type*} [CommRing K] (E : Nat → K) (Z : K)
    (mirror : ∀ j : Fin 5, E (9 - j.val) = Z - E j.val) (i : Fin 5) :
    ((List.range 10).map (fun j => if i.val = j then 1 else E i.val - E j)).prod =
      (2 * E i.val - Z) *
        ∏ j : Fin 5, if i = j then 1 else (E i.val - E j.val) * (E i.val + E j.val - Z) := by
  have h0 : E 9 = Z - E 0 := mirror 0
  have h1 : E 8 = Z - E 1 := mirror 1
  have h2 : E 7 = Z - E 2 := mirror 2
  have h3 : E 6 = Z - E 3 := mirror 3
  have h4 : E 5 = Z - E 4 := mirror 4
  have hr : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have hsub (a b : K) : a - (Z - b) = a + b - Z := by ring
  have hdiag (a : K) : a + a = 2 * a := by ring
  fin_cases i <;>
    norm_num [hr, h0, h1, h2, h3, h4, hsub, hdiag, Fin.prod_univ_succ] <;> ac_rfl

private theorem head_product {K : Type*} [CommMonoid K] (f : Nat → K) :
    ((List.range 5).map f).prod = ∏ i : Fin 5, f i.val := by
  rw [Fin.prod_univ_def]
  rfl

/-- Evaluation of the exact five-factor prefix of `rawFactors`, with no
distinctness, characteristic, or nonvanishing hypothesis. -/
theorem eval_diffNum_five_orbital {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) :
    let X : Fin 5 → K := fun i => eval (atClock i.val) y
    let Z := eval zd y
    let t := fun i => 2 * X i - Z
    let v := fun i => (t i)^2
    (4 : K)^20 * eval (zProd ((List.range 5).map diffNum)) y =
      (∏ i : Fin 5, t i) *
        (((v 0 - v 1) * (v 0 - v 2) * (v 1 - v 2)) *
          (((v 0 - v 3) * (v 1 - v 3) * (v 2 - v 3)) *
            ((v 0 - v 4) * (v 1 - v 4) * (v 2 - v 4)) * (v 3 - v 4)))^2 := by
  dsimp only
  let E := fun i : Nat => eval (atClock i) y
  let X := fun i : Fin 5 => E i.val
  let Z := eval zd y
  have mirror (j : Fin 5) : E (9 - j.val) = Z - E j.val := by
    fin_cases j
    · exact eval_sub zd [Int.ofNat D] y
    · exact eval_sub zd [Int.ofNat (4 * D)] y
    · exact eval_sub zd [Int.ofNat (7 * D)] y
    · exact eval_sub zd ad y
    · exact eval_sub zd md y
  have row (i : Fin 5) :
      eval (diffNum i.val) y = (2 * X i - Z) *
        ∏ j : Fin 5, if i = j then 1 else (X i - X j) * (X i + X j - Z) := by
    rw [diffNum, zProd, eval_prodZ root, eval_omit]
    exact reflected_row E Z mirror i
  have hprod : eval (zProd ((List.range 5).map diffNum)) y =
      ∏ i : Fin 5, eval (diffNum i.val) y := by
    simpa only [zProd, eval_prodZ root, List.map_map, Function.comp_def] using
      head_product (fun i => eval (diffNum i) y)
  calc
    _ = (4 : K)^20 *
        (∏ i : Fin 5, (2 * X i - Z) *
          ∏ j : Fin 5, if i = j then 1 else (X i - X j) * (X i + X j - Z)) :=
      congrArg (fun x : K => (4 : K)^20 * x)
        (hprod.trans (Finset.prod_congr rfl (fun i _ => row i)))
    _ = _ := mirrored_head_orbital_product X Z

end RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard
