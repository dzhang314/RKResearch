module

public import AuditSDIRK8RowWeight
import Init.Data.Array.Lemmas
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The actual rear-right block agrees with its reflected expression even
at entries clipped by strict triangularity. No symmetry or order used. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue

namespace ConstructorInternal

theorem matAt_mat {m n i j : ℕ} (hi : i < m) (hj : j < n)
    (f : ℕ → ℕ → QP) : matAt (mat m n f) i j = f i j := by
  change vecAt (((List.range m).map fun k => vec n (f k)).toArray.getD i #[]) j = _
  rw [rangeMapAt _ _ _ _ hi, vecAt_vec _ _ _ hj]

theorem decode_size (r : ResidueVector) (d : QP) : (decode r d).size = 4 := by
  simp only [decode, vec, Array.size_push, List.size_toArray, List.length_map, List.length_range]

/-- The actual five-row prefix is strictly lower before the final clipping. -/
theorem prefixRows_upper_empty (r : ResidueMatrix) (d : QP) (i j : Fin 5)
    (hij : i.val ≤ j.val) : matAt (prefixRows r d) i.val j.val = [] := by
  have hi := i.isLt
  have hj := j.isLt
  have casesI : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases casesI with h0 | h1 | h2 | h3 | h4
  · have hc : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    rcases hc with hc | hc | hc | hc | hc <;> rw [h0, hc] <;> rfl
  · have hc : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    rcases hc with hc | hc | hc | hc <;> rw [h1, hc] <;> rfl
  · have hc : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
    rcases hc with hc | hc | hc <;> rw [h2, hc] <;> rfl
  · have hn : ¬j.val < 3 := by omega
    rw [h3]
    change vecAt (vec 5 fun k =>
      if k < 3 then dot 3 (matAt r 3) (fun l => (card k).getD l []) else []) j.val = []
    rw [vecAt_vec _ _ _ j.isLt, ite_eq_right hn]
  · have hj4 : j.val = 4 := by omega
    rw [h4, hj4]
    change vecAt ((decode (r.getD 4 #[]) d).push []) 4 = []
    let a := decode (r.getD 4 #[]) d
    have h : vecAt (a.push []) a.size = [] := by
      simp only [vecAt, Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
    simpa only [a, decode_size] using h

end ConstructorInternal

abbrev selectedDefect : ResidueVector :=
  defectColumn factorHeads.2 (vec 5 fun i => vecAt runningRecips i)
    (vec 5 fun i => vecAt runningRecips (5+i)) (vecAt runningRecips 10)

abbrev selectedInputs : ResidueMatrix := inputRows selectedDefect
abbrev selectedActions : ResidueMatrix := actionRows selectedInputs
abbrev selectedPivotInv : QP := qmul ell (vecAt runningRecips 11)
abbrev selectedPrefix : ResidueMatrix := prefixRows selectedActions selectedPivotInv

/-- Expose exactly the cross let binding of tableau. -/
abbrev selectedCross : ResidueMatrix :=
  mat 5 5 fun i j => qmul (vecAt tableau.weights (4-j)) (matAt selectedPrefix (4-j) i)

theorem strictLower_upper_empty (i j : Fin 10) (h : i.val ≤ j.val) :
    matAt tableau.strictLower i.val j.val = [] := by
  simp only [tableau, matAt_mat i.isLt j.isLt, ite_eq_left h]

/-- Scalar readout of B minus its identity part; avoids importing a matrix facade. -/
theorem eval_rawB_sub_identity {K : Type*} [Field K] (y : K) (i j : Fin 10) :
    qEval (rawBOf tableau i j) y - (if i = j then 1 else 0) =
      qEval (matAt tableau.strictLower i.val j.val) y := by
  by_cases h : j < i
  · simp only [rawBOf, ite_eq_right (ne_of_gt h), ite_eq_left h, sub_zero]
  · have hle : i.val ≤ j.val := le_of_not_gt h
    rw [strictLower_upper_empty i j hle]
    have hz : qEval ([] : QP) y = 0 := rfl
    by_cases he : i = j
    · simp only [rawBOf, ite_eq_left he, eval_one, sub_self, hz]
    · simp only [rawBOf, ite_eq_right he, ite_eq_right h, hz, sub_zero]

/-- Actual rear-right entry, with reflected row index and physical tail column.
The formula is also valid on and above the diagonal within this block. -/
theorem eval_tableau_rear_right {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i j : Fin 10)
    (hi : 5 ≤ i.val) (hj : 5 ≤ j.val) :
    qEval (rawBOf tableau i j) y - (if i = j then 1 else 0) =
      qEval (vecAt inverseWeightResidues i.val) y *
        qEval (matAt selectedCross (9-i.val) (j.val-5)) y := by
  have hN : matAt tableau.strictLower i.val j.val =
      if i.val ≤ j.val then [] else
        qmul (vecAt inverseWeightResidues i.val) (matAt selectedCross (9-i.val) (j.val-5)) := by
    simp only [tableau, matAt_mat i.isLt j.isLt, ite_eq_right (Nat.not_lt.mpr hi),
      ite_eq_right (Nat.not_lt.mpr hj)]
    unfold inverseWeightResidues
    rfl
  rw [eval_rawB_sub_identity, hN]
  by_cases h : i.val ≤ j.val
  · have hi10 := i.isLt
    have hj10 := j.isLt
    have hr : 9-i.val < 5 := by omega
    have hc : j.val-5 < 5 := by omega
    have hp : 4-(j.val-5) < 5 := by omega
    have hz : matAt selectedPrefix (4-(j.val-5)) (9-i.val) = [] :=
      prefixRows_upper_empty selectedActions selectedPivotInv ⟨_, hp⟩ ⟨_, hr⟩ (by
        change 4-(j.val-5) ≤ 9-i.val
        omega)
    have cross_read : matAt selectedCross (9-i.val) (j.val-5) =
        qmul (vecAt tableau.weights (4-(j.val-5)))
          (matAt selectedPrefix (4-(j.val-5)) (9-i.val)) := matAt_mat hr hc _
    have hzero : qEval ([] : QP) y = 0 := rfl
    simp only [ite_eq_left h, cross_read, hz, qmul, eval_mulQ root, hzero, mul_zero]
  · simp only [ite_eq_right h, qmul, eval_mulQ root]

end RKResearch.Certified.SDIRK8ACWordWitness
