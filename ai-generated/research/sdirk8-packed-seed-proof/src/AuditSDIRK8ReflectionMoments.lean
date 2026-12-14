module

public import AuditSDIRK8RearActionJoin
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Literal reflection of the ten stored weights and clocks. The odd
centered self-pair vanishes by the existing finite involution theorem,
without an adjoint identity for B or any paid order conditions. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

private theorem rev_val_ten (i : Fin 10) : i.rev.val = 9-i.val := by
  simp only [Fin.val_rev]
  omega

private theorem headIndex_rev_ten (i : Fin 10) : headIndex i.rev.val = headIndex i.val := by
  have hi := i.isLt
  simp only [rev_val_ten, headIndex]
  split <;> split <;> omega

private theorem fiveValues_rev_ten (v : ResidueVector) (i : Fin 10) :
    vecAt (fiveValues v) i.rev.val = vecAt (fiveValues v) i.val := by
  have hi := i.rev.isLt
  simp only [fiveValues, vecAt_vec _ _ _ hi, vecAt_vec _ _ _ i.isLt, headIndex_rev_ten]

/-- The output weights are reflected literally, before field evaluation. -/
theorem raw_selected_weight_reflected (i : Fin 10) :
    rawWeightOf tableau i.rev = rawWeightOf tableau i := by
  let v := vec 5 fun j =>
    qmul (vecAt factorHeads.2 j) (vecAt (vec 5 fun k => vecAt runningRecips k) j)
  change vecAt (fiveValues v) i.rev.val = vecAt (fiveValues v) i.val
  exact fiveValues_rev_ten v i

private theorem raw_clock_initial_reflected (i : ℕ) (hi : i < 5) :
    vecAt clocks (9-i) = qsub z (vecAt clocks i) := by
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals rfl

private theorem eval_front_clock_reflected {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 10) (hi : i.val < 5) :
    qEval (vecAt clocks i.rev.val) y = qEval z y - qEval (vecAt clocks i.val) y :=
  (congrArg (fun q : QP => qEval q y)
    ((congrArg (vecAt clocks) (rev_val_ten i)).trans (raw_clock_initial_reflected i.val hi))).trans
      (eval_qsub root z (vecAt clocks i.val))

private theorem complement_flip {K : Type*} [AddCommGroup K] (a b z : K) (h : b = z-a) :
    a = z-b := by
  rw [h, sub_sub_cancel]

/-- Actual clocks occur in reflected pairs at every selector root. -/
theorem eval_selected_clock_reflected {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 10) :
    qEval (vecAt clocks i.rev.val) y = qEval z y - qEval (vecAt clocks i.val) y := by
  by_cases hi : i.val < 5
  · exact eval_front_clock_reflected root i hi
  · have hj : i.rev.val < 5 := by rw [rev_val_ten]; omega
    have h := eval_front_clock_reflected root i.rev hj
    rw [Fin.rev_rev] at h
    exact complement_flip _ _ _ h

/-- Twice the actual clock minus the interval length, avoiding division. -/
def selectedCenteredClock {K : Type*} [Field K] (y : K) (i : Fin 10) : K :=
  2*qEval (vecAt clocks i.val) y - qEval z y

private theorem center_complement {K : Type*} [CommRing K] (x z : K) :
    2*(z-x)-z = -(2*x-z) := by ring

theorem eval_selected_centered_clock_reflected {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 10) :
    selectedCenteredClock y i.rev = -selectedCenteredClock y i :=
  (congrArg (fun t : K => 2*t-qEval z y) (eval_selected_clock_reflected root i)).trans
    (center_complement (qEval (vecAt clocks i.val) y) (qEval z y))

/-- Each centered power acquires precisely the factor (-1)^n. -/
theorem eval_selected_centered_power_reflected {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 10) (n : ℕ) :
    selectedCenteredClock y i.rev ^ n = (-1 : K)^n * selectedCenteredClock y i ^ n := by
  rw [eval_selected_centered_clock_reflected root i, neg_pow]

/-- An odd centered power times an arbitrary reflected self-pair has zero
weighted sum. There is no assumption about the sign of the weights. -/
theorem eval_selected_odd_reflected_self_pair {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (u : Fin 10 → K) {n : ℕ} (odd : Odd n) :
    (∑ i : Fin 10, qEval (rawWeightOf tableau i) y * selectedCenteredClock y i ^ n *
      (u i.rev*u i)) = 0 := by
  let w (i : Fin 10) := qEval (rawWeightOf tableau i) y * selectedCenteredClock y i ^ n *
    (u i.rev*u i)
  have flip (i : Fin 10) : w i.rev = -w i := by
    dsimp only [w]
    rw [raw_selected_weight_reflected i, eval_selected_centered_power_reflected root i n,
      odd.neg_one_pow, neg_one_mul, Fin.rev_rev, mul_comm (u i) (u i.rev), mul_neg, neg_mul]
  change (∑ i : Fin 10, w i) = 0
  refine Finset.sum_ninvolution (s := Finset.univ) (f := w) (g := Fin.rev) ?_ ?_ ?_ ?_
  · intro i
    rw [flip i, add_neg_cancel]
  · intro i _ he
    have hv := congrArg (fun j : Fin 10 => j.val) he
    rw [rev_val_ten] at hv
    have hi := i.isLt
    omega
  · intro i
    exact Finset.mem_univ _
  · exact Fin.rev_rev

end RKResearch.Certified.SDIRK8ACWordWitness
