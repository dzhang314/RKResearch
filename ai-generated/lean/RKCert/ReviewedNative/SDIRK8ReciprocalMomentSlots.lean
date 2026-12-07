module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentWord
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Pay the two explicit boundary slots of the reciprocal moment
pencil. The left clock shifts evaluation weights, whereas the right
clock uses the factorial step identity. No cell-table expansion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

def leftStep (x : R) : Option (Pair R)→Head4 R→Head4 R
  | none,p=>hopHead x p
  | some q,p=>Head4.comb q.z (leftClockHead p) (-q.x) p

def rightStep (x : R) : Option (Pair R)→Head4 R→Head4 R
  | none,p=>hopHead x p
  | some q,p=>Head4.comb q.z (rightClockHead p) (-q.x) p

theorem left_slot_on_word (x : R) (op : Option (Pair R)) (l : Head4 R)
    (last : l.h3=0) (w : List (Option (Pair R))) (f : ℕ→R) :
    leftEval l (reciprocalApply x (op::w) f)=
      leftEval (leftStep x op l) (reciprocalApply x w f) := by
  cases op with
  | none=>
    simp only [reciprocalApply,leftEval,leftStep,hopHead,Head4.comb,Head4.shift,last]
    ring
  | some p=>
    norm_num [reciprocalApply,leftEval,leftStep,leftClockHead,Head4.comb,last]
    ring

theorem right_slot (x : R) (op : Option (Pair R)) (r : Head4 R)
    (last : r.h3=0) (j : ℕ) (budget : j≤4) :
    reciprocalApply x [op] r.eval j=(rightStep x op r).eval j := by
  cases op with
  | none=>
    simp only [reciprocalApply,rightStep,hopHead,Head4.eval_comb,Head4.eval_shift r last]
    ring
  | some p=>
    simp only [reciprocalApply,rightStep,Head4.eval_comb,
      rightClock_eval r last j (by omega : j+2<7)]
    ring

theorem slots_mass (x : R) (p q : Option (Pair R)) (l r : Head4 R)
    (ll : l.h3=0) (rr : r.h3=0) :
    leftEval l (reciprocalApply x [p,q] r.eval)=
      (readPair (leftStep x p l) (rightStep x q r)).m := by
  rw [left_slot_on_word x p l ll [q] r.eval]
  unfold leftEval readPair
  rw [right_slot x q r rr 0 (by decide),right_slot x q r rr 1 (by decide),
    right_slot x q r rr 2 (by decide),right_slot x q r rr 3 (by decide)]

theorem slots_strict (x : R) (p q : Option (Pair R)) (l r : Head4 R)
    (ll : l.h3=0) (rr : r.h3=0) :
    leftEval l (reciprocalApply x [p,none,q] r.eval)=
      strictSlot x (readPair (leftStep x p l) (rightStep x q r)) := by
  rw [left_slot_on_word x p l ll [none,q] r.eval]
  simp only [leftEval,strictSlot,readPair,reciprocalApply]
  rw [right_slot x q r rr 0 (by decide),right_slot x q r rr 1 (by decide),
    right_slot x q r rr 2 (by decide),right_slot x q r rr 3 (by decide),
    right_slot x q r rr 4 (by decide)]
  ring

theorem slots_clock (x : R) (p q : Option (Pair R)) (l r : Head4 R)
    (ll : l.h3=0) (rr : r.h3=0) :
    leftEval l (reciprocalApply x [p,some ⟨0,1⟩,q] r.eval)=
      (readPair (leftStep x p l) (rightStep x q r)).c := by
  rw [left_slot_on_word x p l ll [some ⟨0,1⟩,q] r.eval]
  simp only [leftEval,readPair,reciprocalApply]
  rw [right_slot x q r rr 0 (by decide),right_slot x q r rr 1 (by decide),
    right_slot x q r rr 2 (by decide),right_slot x q r rr 3 (by decide),
    right_slot x q r rr 4 (by decide)]
  norm_num
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
