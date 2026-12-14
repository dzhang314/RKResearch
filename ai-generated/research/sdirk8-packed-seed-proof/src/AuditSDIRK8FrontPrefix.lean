module

public import AuditSDIRK8FrontProfiles
public import AuditSDIRK8ThreeTapFront
import Init.Data.Array.Lemmas
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

/-! The actual five stored prefix rows act on the four stored input columns.
This is before the separate read through physical clipping in B. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

private def prefixSum {K : Type*} [Field K] (y : K) (L T : ResidueMatrix)
    (i : ℕ) (k : Fin 4) : K :=
  ∑ j : Fin 5, qEval (matAt L i j.val) y * qEval (matAt T j.val k.val) y

private theorem eval_nil_entry {K : Type*} [Field K] (y : K) : qEval ([] : QP) y = 0 := rfl

private theorem fixed_prefix_taps {K : Type*} [Field K] (y : K)
    (R T : ResidueMatrix) (d : QP) (k : Fin 4) :
    prefixSum y (prefixRows R d) T 0 k = 0 ∧
    prefixSum y (prefixRows R d) T 1 k = ((3 : ℚ) : K)*qEval (matAt T 0 k.val) y ∧
    prefixSum y (prefixRows R d) T 2 k =
      ((9/5 : ℚ) : K)*qEval (matAt T 0 k.val) y + ((21/5 : ℚ) : K)*qEval (matAt T 1 k.val) y := by
  let t (j : ℕ) := qEval (matAt T j k.val) y
  let Z := qEval ([] : QP) y
  have hz : Z = 0 := eval_nil_entry y
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [prefixSum, Fin.sum_univ_five]
  · change Z*t 0 + Z*t 1 + Z*t 2 + Z*t 3 + Z*t 4 = 0
    rw [hz]
    simp only [zero_mul, add_zero]
  · change qEval ([3] : QP) y*t 0 + Z*t 1 + Z*t 2 + Z*t 3 + Z*t 4 = _
    rw [hz]
    simp only [eval_rat_singleton, zero_mul, add_zero]
    rfl
  · change qEval ([9/5] : QP) y*t 0 + qEval ([21/5] : QP) y*t 1 + Z*t 2 + Z*t 3 + Z*t 4 = _
    rw [hz]
    simp only [eval_rat_singleton, zero_mul, add_zero]
    rfl

private theorem opening_scalar_actions {K : Type*} [Field K] [CharZero K] (k : Fin 4) :
    normalizedActionProfile ((1 : ℚ) : K) (((1 : ℚ) : K)*((1 : ℚ) : K))
      ((1 : ℚ) : K) k = 0 ∧
    normalizedActionProfile ((4 : ℚ) : K) (((4 : ℚ) : K)*((4 : ℚ) : K))
      ((-2 : ℚ) : K) k = ((3 : ℚ) : K)*normalizedInputProfile ((1 : ℚ) : K) ((1 : ℚ) : K) k ∧
    normalizedActionProfile ((7 : ℚ) : K) (((7 : ℚ) : K)*((7 : ℚ) : K))
      ((11/5 : ℚ) : K) k =
      ((9/5 : ℚ) : K)*normalizedInputProfile ((1 : ℚ) : K) ((1 : ℚ) : K) k +
        ((21/5 : ℚ) : K)*normalizedInputProfile ((4 : ℚ) : K) ((-2 : ℚ) : K) k := by
  fin_cases k <;> norm_num [normalizedInputProfile, normalizedActionProfile, Rat.cast_div]

private theorem eval_fixed_prefix_of_profiles {K : Type*} [Field K] [CharZero K] (y : K)
    (R T : ResidueMatrix) (d : QP) (i : Fin 3) (k : Fin 4)
    (t0 : qEval (matAt T 0 k.val) y = normalizedInputProfile ((1 : ℚ) : K) ((1 : ℚ) : K) k)
    (t1 : qEval (matAt T 1 k.val) y = normalizedInputProfile ((4 : ℚ) : K) ((-2 : ℚ) : K) k)
    (r0 : qEval (matAt R 0 k.val) y =
      normalizedActionProfile ((1 : ℚ) : K) (((1 : ℚ) : K)*((1 : ℚ) : K)) ((1 : ℚ) : K) k)
    (r1 : qEval (matAt R 1 k.val) y =
      normalizedActionProfile ((4 : ℚ) : K) (((4 : ℚ) : K)*((4 : ℚ) : K)) ((-2 : ℚ) : K) k)
    (r2 : qEval (matAt R 2 k.val) y =
      normalizedActionProfile ((7 : ℚ) : K) (((7 : ℚ) : K)*((7 : ℚ) : K)) ((11/5 : ℚ) : K) k) :
    prefixSum y (prefixRows R d) T i.val k = qEval (matAt R i.val k.val) y := by
  have tap := fixed_prefix_taps y R T d k
  have model := opening_scalar_actions (K := K) k
  fin_cases i
  · exact tap.1.trans (model.1.symm.trans r0.symm)
  · exact tap.2.1.trans ((congrArg (fun x : K => ((3 : ℚ) : K)*x) t0).trans
      (model.2.1.symm.trans r1.symm))
  · exact tap.2.2.trans ((congrArg₂ (fun x w : K => ((9/5 : ℚ) : K)*x+((21/5 : ℚ) : K)*w)
      t0 t1).trans (model.2.2.symm.trans r2.symm))

private theorem opening_profile_of_raw {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 10) (k : Fin 4) (x g : ℚ)
    (hx : vecAt clocks i.val = [x]) (hg : vecAt selectedDefect i.val = [g]) :
    qEval (matAt selectedInputs i.val k.val) y = normalizedInputProfile (x : K) (g : K) k ∧
    qEval (matAt selectedActions i.val k.val) y =
      normalizedActionProfile (x : K) ((x : K)*(x : K)) (g : K) k := by
  have ex := (congrArg (fun p : QP => qEval p y) hx).trans (eval_rat_singleton x y)
  have eg := (congrArg (fun p : QP => qEval p y) hg).trans (eval_rat_singleton g y)
  exact ⟨(eval_selected_input_profile root i k).trans
      (congrArg₂ (fun a b : K => normalizedInputProfile a b k) ex eg),
    (eval_selected_action_profile root i k).trans
      (congrArg₂ (fun a b : K => normalizedActionProfile a (a*a) b k) ex eg)⟩

private theorem eval_prefix_first_three {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 3) (k : Fin 4) :
    prefixSum y selectedPrefix selectedInputs i.val k = qEval (matAt selectedActions i.val k.val) y := by
  have p := opening_profile_of_raw root (0 : Fin 10) k 1 1 rfl
    (selectedDefect_at_opening (0 : Fin 4))
  have q := opening_profile_of_raw root (1 : Fin 10) k 4 (-2) rfl
    (selectedDefect_at_opening (1 : Fin 4))
  have r := opening_profile_of_raw root (2 : Fin 10) k 7 (11/5) rfl
    (selectedDefect_at_opening (2 : Fin 4))
  exact eval_fixed_prefix_of_profiles y selectedActions selectedInputs selectedPivotInv i k
    p.1 q.1 p.2 q.2 r.2

private theorem fourth_prefix_taps {K : Type*} [Field K] (y : K)
    (R T : ResidueMatrix) (d : QP) (k : Fin 4) :
    prefixSum y (prefixRows R d) T 3 k =
      ∑ j : Fin 3, qEval (dot 3 (matAt R 3) (fun l => (card j.val).getD l [])) y *
        qEval (matAt T j.val k.val) y := by
  let p (j : ℕ) := dot 3 (matAt R 3) (fun l => (card j).getD l [])
  have read (j : Fin 5) : matAt (prefixRows R d) 3 j.val =
      if j.val < 3 then p j.val else [] := by
    change vecAt (vec 5 fun l => if l < 3 then p l else []) j.val = _
    exact vecAt_vec _ _ _ j.isLt
  have head (j : Fin 3) : qEval (matAt (prefixRows R d) 3 j.val) y =
      qEval (p j.val) y := by
    have hj := read (Fin.castAdd 2 j)
    change matAt (prefixRows R d) 3 j.val = (if j.val < 3 then p j.val else []) at hj
    rw [hj, ite_eq_left j.isLt]
  have tail (j : Fin 2) : qEval (matAt (prefixRows R d) 3 (Fin.natAdd 3 j).val) y = 0 := by
    have hn : ¬ (Fin.natAdd 3 j).val < 3 := Nat.not_lt_of_ge (Nat.le_add_right 3 j.val)
    rw [read (Fin.natAdd 3 j), ite_eq_right hn, eval_nil_entry]
  rw [prefixSum, Fin.sum_univ_add (a := 3) (b := 2)]
  simp only [head, tail, Fin.val_castAdd, zero_mul, Finset.sum_const_zero, add_zero, p]

private theorem eval_prefix_fourth {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (k : Fin 4) :
    prefixSum y selectedPrefix selectedInputs 3 k = qEval (matAt selectedActions 3 k.val) y :=
  (fourth_prefix_taps y selectedActions selectedInputs selectedPivotInv k).trans
    (eval_three_tap_action_of_compatible root (selectedActions.getD 3 #[])
      (eval_fourth_prefix_compatible root) k)

private theorem padded_decode_sum {K : Type*} [Field K] (y : K)
    (v : ResidueVector) (hv : v.size = 4) (t : ℕ → K) :
    (∑ j : Fin 5, qEval (vecAt (v.push []) j.val) y * t j.val) =
      ∑ j : Fin 4, qEval (vecAt v j.val) y * t j.val := by
  have head (j : Fin 4) : vecAt (v.push []) j.val = vecAt v j.val := by
    have hj : j.val < v.size := by rw [hv]; exact j.isLt
    simp only [vecAt, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hj,
      Array.getElem?_eq_getElem hj]
  have tail : vecAt (v.push []) 4 = [] := by
    have h : vecAt (v.push []) v.size = [] := by
      simp only [vecAt, Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
    simpa only [hv] using h
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, head, tail, eval_nil_entry, zero_mul, add_zero]

private theorem fifth_prefix_taps {K : Type*} [Field K] (y : K)
    (R T : ResidueMatrix) (d : QP) (k : Fin 4) :
    prefixSum y (prefixRows R d) T 4 k =
      ∑ j : Fin 4, qEval (vecAt (decode (R.getD 4 #[]) d) j.val) y *
        qEval (matAt T j.val k.val) y := by
  let v := decode (R.getD 4 #[]) d
  change (∑ j : Fin 5, qEval (vecAt (v.push []) j.val) y * qEval (matAt T j.val k.val) y) = _
  exact padded_decode_sum y v (decode_size _ _) (fun j : ℕ => qEval (matAt T j k.val) y)

private theorem eval_prefix_fifth {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (k : Fin 4) :
    prefixSum y selectedPrefix selectedInputs 4 k = qEval (matAt selectedActions 4 k.val) y :=
  (fifth_prefix_taps y selectedActions selectedInputs selectedPivotInv k).trans
    (eval_actual_decode_action root (selectedActions.getD 4 #[]) k)

/-- The actual top-left block gives the prescribed actions of the four input
columns at every selector root. This theorem is about the stored prefix. -/
theorem eval_selected_prefix_action {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 5) (k : Fin 4) :
    (∑ j : Fin 5, qEval (matAt selectedPrefix i.val j.val) y *
      qEval (matAt selectedInputs j.val k.val) y) = qEval (matAt selectedActions i.val k.val) y := by
  change prefixSum y selectedPrefix selectedInputs i.val k = _
  have hi := i.isLt
  rcases (show i.val < 3 ∨ i.val = 3 ∨ i.val = 4 from by omega) with hf | hf | hf
  · exact eval_prefix_first_three root ⟨i.val, hf⟩ k
  · rw [hf]
    exact eval_prefix_fourth root k
  · rw [hf]
    exact eval_prefix_fifth root k

end RKResearch.Certified.SDIRK8ACWordWitness
