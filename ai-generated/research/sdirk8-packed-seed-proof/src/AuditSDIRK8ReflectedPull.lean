module

public import AuditSDIRK8ReflectedEntries
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

/-- Pull the actual normalized primitive through the reflected word pairing.
The read is exactly the dot product of the reflected weighted row with the
right input, written as a scalar sum. -/
theorem eval_selected_reflected_primitive_pull_of_corner
    {K : Type _} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (corner : ∀ i j : Fin 5, qEval (matAt selectedCorner i.val j.val) y =
      qEval (matAt selectedCorner j.val i.val) y)
    (u v : Fin 10 → K) :
    let w (i : Fin 10) := qEval (rawWeightOf tableau i) y
    let B (i j : Fin 10) := qEval (rawBOf tableau i j) y
    let step (v : Fin 10 → K) (i : Fin 10) := ∑ j : Fin 10, B i j*v j
    let read (u v : Fin 10 → K) := ∑ i : Fin 10, w i*u i.rev*v i
    read u (step v) = read (step u) v := by
  let w (i : Fin 10) := qEval (rawWeightOf tableau i) y
  let B (i j : Fin 10) := qEval (rawBOf tableau i j) y
  have weighted (i j : Fin 10) : w i*B i j = w j*B j.rev i.rev :=
    eval_selected_weighted_entry_reflected_of_corner root corner i j
  have coefficient (i j : Fin 10) :
      w i*u i.rev*(B i j*v j) = w j*(B j.rev i.rev*u i.rev)*v j := by
    rw [mul_mul_mul_comm, weighted i j]
    simp only [mul_assoc]
  have reindex (j : Fin 10) :
      (∑ i : Fin 10, B j.rev i.rev*u i.rev) = ∑ i : Fin 10, B j.rev i*u i := by
    simpa only [Fin.revPerm_apply] using
      (Equiv.sum_comp (Fin.revPerm : Fin 10 ≃ Fin 10) (fun i => B j.rev i*u i))
  change (∑ i : Fin 10, w i*u i.rev*(∑ j : Fin 10, B i j*v j)) =
    ∑ j : Fin 10, w j*(∑ i : Fin 10, B j.rev i*u i)*v j
  calc
    _ = ∑ i : Fin 10, ∑ j : Fin 10, w i*u i.rev*(B i j*v j) := by
      simp only [Finset.mul_sum]
    _ = ∑ j : Fin 10, ∑ i : Fin 10, w i*u i.rev*(B i j*v j) :=
      Finset.sum_comm (f := fun i j => w i*u i.rev*(B i j*v j))
    _ = ∑ j : Fin 10, w j*(∑ i : Fin 10, B j.rev i.rev*u i.rev)*v j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => coefficient i j
    _ = _ := by simp only [reindex]

/-- The actual reflected clock pulls to multiplication by z minus the clock,
with the same left/right convention as the paired word read. -/
theorem eval_selected_reflected_clock_pull {K : Type _} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (u v : Fin 10 → K) :
    let w (i : Fin 10) := qEval (rawWeightOf tableau i) y
    let x (i : Fin 10) := qEval (vecAt clocks i.val) y
    let read (u v : Fin 10 → K) := ∑ i : Fin 10, w i*u i.rev*v i
    read u (fun i => v i*x i) = read (fun i => u i*(qEval z y-x i)) v := by
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_selected_clock_reflected root i, sub_sub_cancel]
  simp only [mul_assoc, mul_comm (v i) (qEval (vecAt clocks i.val) y)]

end RKResearch.Certified.SDIRK8ACWordWitness
