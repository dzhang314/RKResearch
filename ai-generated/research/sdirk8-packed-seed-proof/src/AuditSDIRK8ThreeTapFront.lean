module

public import AuditSDIRK8ActualDecodeAction

public section

/-! If the fourth coordinate agrees with the three-cardinal interpolation,
the actual decoder reduces to its uncorrected first three taps. This uses
the already checked four-tap action, not another interpolation proof. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

private theorem eval_three_taps_of_full {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (T : ResidueMatrix) (r : ResidueVector) (d : QP)
    (compatible : qEval (vecAt r 3) y = qEval (dot 3 (vecAt r) (fun i => h.getD i [])) y)
    (k : Fin 4)
    (full : (∑ i : Fin 4, qEval (vecAt (decode r d) i.val) y *
      qEval (matAt T i.val k.val) y) = qEval (vecAt r k.val) y) :
    (∑ i : Fin 3, qEval (dot 3 (vecAt r) (fun j => (card i.val).getD j [])) y *
      qEval (matAt T i.val k.val) y) = qEval (vecAt r k.val) y := by
  let v := lastSelector r d
  let u := vec 3 fun i =>
    qsub (dot 3 (vecAt r) (fun j => (card i).getD j [])) (qmul v (read (card i) aSeed))
  have size_u : u.size = 3 := by
    simp only [u, vec, List.size_toArray, List.length_map, List.length_range]
  have ev : qEval v y = 0 := by
    simp only [v, lastSelector, qmul, eval_mulQ root, eval_qsub root, compatible,
      sub_self, zero_mul]
  have head (i : Fin 3) :
      qEval (vecAt (decode r d) i.val) y =
        qEval (dot 3 (vecAt r) (fun j => (card i.val).getD j [])) y := by
    have hi : i.val < u.size := by rw [size_u]; exact i.isLt
    have hpush : vecAt (u.push v) i.val = vecAt u i.val := by
      simp only [vecAt, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hi,
        Array.getElem?_eq_getElem hi]
    change qEval (vecAt (u.push v) i.val) y = _
    rw [hpush]
    dsimp only [u]
    rw [vecAt_vec _ _ _ i.isLt, eval_qsub root, qmul, eval_mulQ root, ev, zero_mul, sub_zero]
  have tail : qEval (vecAt (decode r d) 3) y = 0 := by
    have hpush : vecAt (u.push v) u.size = v := by
      simp only [vecAt, Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
    have h3 : vecAt (u.push v) 3 = v := by simpa only [size_u] using hpush
    change qEval (vecAt (u.push v) 3) y = 0
    exact (congrArg (fun p : QP => qEval p y) h3).trans ev
  rw [Fin.sum_univ_castSucc] at full
  simpa only [Fin.val_castSucc, Fin.val_last, head, tail, zero_mul, add_zero] using full

/-- The actual first three input rows reproduce any compatible four-coordinate
row via the uncorrected cardinal taps used by the fourth prefix row. -/
theorem eval_three_tap_action_of_compatible {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (r : ResidueVector)
    (compatible : qEval (vecAt r 3) y = qEval (dot 3 (vecAt r) (fun i => h.getD i [])) y)
    (k : Fin 4) :
    (∑ i : Fin 3, qEval (dot 3 (vecAt r) (fun j => (card i.val).getD j [])) y *
      qEval (matAt selectedInputs i.val k.val) y) = qEval (vecAt r k.val) y :=
  eval_three_taps_of_full root selectedInputs r selectedPivotInv compatible k
    (eval_actual_decode_action root r k)

end RKResearch.Certified.SDIRK8ACWordWitness
