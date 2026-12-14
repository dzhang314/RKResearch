module

public import RKCert.ReviewedNative.SmallIntegerRootResidue
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-! A cleared product observation: no rational operations occur in its kernel check. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.ClearedProduct

def mulZ (P : ZP) (degree : Nat) (p q : ZP) : ZP :=
  SmallResidue.normalize 0 P degree (mul p q)

def prodZ (P : ZP) (degree : Nat) (xs : List ZP) : ZP :=
  xs.foldl (mulZ P degree) [1]

def check (P : ZP) (degree : Nat) (xs : List ZP) (expected : Nat) : Bool :=
  zeroed (sub (prodZ P degree xs) [Int.ofNat expected])

section
variable {K : Type*} [CommRing K] {P : ZP} {y : K}

theorem eval_mulZ (root : eval P y = 0) (degree : Nat) (p q : ZP) :
    eval (mulZ P degree p q) y = eval p y * eval q y := by
  rw [mulZ, SmallResidue.eval_normalize 0 (by simp) root, eval_mul]

theorem eval_foldl (root : eval P y = 0) (degree : Nat) (xs : List ZP) (acc : ZP) :
    eval (xs.foldl (mulZ P degree) acc) y =
      eval acc y * (xs.map (fun p => eval p y)).prod := by
  induction xs generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, eval_mulZ root]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

theorem eval_prodZ (root : eval P y = 0) (degree : Nat) (xs : List ZP) :
    eval (prodZ P degree xs) y = (xs.map (fun p => eval p y)).prod := by
  rw [prodZ, eval_foldl root]
  simp [eval]

/-- At any root of the supplied relation, the cleared factor product has the checked value. -/
theorem eval_check (root : eval P y = 0) {degree : Nat} {xs : List ZP} {expected : Nat}
    (ok : check P degree xs expected = true) :
    (xs.map (fun p => eval p y)).prod = (expected : K) := by
  unfold check at ok
  have h := eval_zeroed ok y
  rw [eval_sub, eval_prodZ root] at h
  simpa only [eval, Int.ofNat_eq_natCast, Int.cast_natCast, mul_zero, add_zero] using sub_eq_zero.mp h

end
end RKResearch.Certified.IntegerPolyRootReplay.ClearedProduct
