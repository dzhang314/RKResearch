module

public import RKCert.ReviewedNative.IntegerPolyClearDen
public import RKCert.ReviewedNative.SmallIntegerRootResidue
public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.IntegerPolyRootReplay.RationalResidue

abbrev QP := List ℚ
abbrev qEval {K : Type*} [Field K] (p : QP) (x : K) : K :=
  RKResearch.Certified.DirectedRatBox.ratHorner p x

def denominator : QP → Nat
  | [] => 1
  | q :: qs => Nat.lcm q.den (denominator qs)

theorem denominator_ne_zero (p : QP) : denominator p ≠ 0 := by
  induction p with
  | nil => decide
  | cons a p ih => exact Nat.lcm_ne_zero a.den_nz ih

theorem denominator_dvd (p : QP) : ∀ q ∈ p, q.den ∣ denominator p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    intro q h
    rcases List.mem_cons.mp h with h | h
    · subst q
      exact Nat.dvd_lcm_left _ _
    · exact (ih q h).trans (Nat.dvd_lcm_right _ _)

def fractions (d : Nat) (p : ZP) : QP :=
  p.map fun (a : Int) => (a : ℚ) / (d : ℚ)

/-- Eliminate high terms over the integers, then put back the scalar denominator. -/
def reduceScaled (P : ZP) (degree d : Nat) (p : ZP) : QP :=
  fractions d (SmallResidue.normalize 0 P degree p)

def normalizeQ (P : ZP) (degree : Nat) (p : QP) : QP :=
  reduceScaled P degree (denominator p) (clearDen (denominator p) p)

def mulQ (P : ZP) (degree : Nat) (p q : QP) : QP :=
  let d := denominator p
  let e := denominator q
  reduceScaled P degree (d * e) (mul (clearDen d p) (clearDen e q))

def addQ (P : ZP) (degree : Nat) (p q : QP) : QP :=
  let d := denominator p
  let e := denominator q
  reduceScaled P degree (d * e)
    (add (scale (e : Int) (clearDen d p)) (scale (d : Int) (clearDen e q)))

def prodQ (P : ZP) (degree : Nat) : List QP → QP
  | [] => [1]
  | p :: ps => mulQ P degree p (prodQ P degree ps)

def inverseObs (P : ZP) (degree : Nat) (p u : QP) : Bool :=
  decide (mulQ P degree p u = [1])

def factorReciprocal (P : ZP) (degree : Nat) (pre post : List QP) (u : QP) : QP :=
  mulQ P degree (prodQ P degree (pre ++ post)) u

section
variable {K : Type*} [Field K] [CharZero K]
variable {P : ZP} {x : K}

theorem eval_fractions (d : Nat) (p : ZP) :
    qEval (fractions d p) x = eval p x / (d : K) := by
  induction p with
  | nil => simp [fractions, qEval, DirectedRatBox.ratHorner, DirectedRatBox.horner, eval]
  | cons a p ih =>
    simp only [fractions, qEval, DirectedRatBox.ratHorner, List.map_cons,
      DirectedRatBox.horner, eval] at ih ⊢
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ih]
    simp only [div_eq_mul_inv]
    ring

theorem eval_reduceScaled (root : eval P x = 0) (degree d : Nat) (f : ZP) :
    qEval (reduceScaled P degree d f) x = eval f x / (d : K) := by
  rw [reduceScaled, eval_fractions, SmallResidue.eval_normalize 0 (by simp) root]

theorem eval_normalizeQ (root : eval P x = 0) (degree : Nat) (p : QP) :
    qEval (normalizeQ P degree p) x = qEval p x := by
  rw [normalizeQ, eval_reduceScaled root, eval_clearDen _ _ _ (denominator_dvd p)]
  have hp : (denominator p : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero p)
  field_simp [hp]

theorem eval_mulQ (root : eval P x = 0) (degree : Nat) (p q : QP) :
    qEval (mulQ P degree p q) x = qEval p x * qEval q x := by
  unfold mulQ
  rw [eval_reduceScaled root, eval_mul,
    eval_clearDen _ _ _ (denominator_dvd p), eval_clearDen _ _ _ (denominator_dvd q), Nat.cast_mul]
  have hp : (denominator p : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero p)
  have hq : (denominator q : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero q)
  field_simp [hp, hq]

theorem eval_addQ (root : eval P x = 0) (degree : Nat) (p q : QP) :
    qEval (addQ P degree p q) x = qEval p x + qEval q x := by
  unfold addQ
  rw [eval_reduceScaled root, eval_add]
  simp only [eval_scale, Int.cast_natCast]
  rw [eval_clearDen _ _ _ (denominator_dvd p), eval_clearDen _ _ _ (denominator_dvd q), Nat.cast_mul]
  have hp : (denominator p : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero p)
  have hq : (denominator q : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero q)
  field_simp [hp, hq]

omit [CharZero K] in
theorem eval_one : qEval ([1] : QP) x = 1 := by
  simp [qEval, DirectedRatBox.ratHorner, DirectedRatBox.horner]

theorem eval_prodQ (root : eval P x = 0) (degree : Nat) (ps : List QP) :
    qEval (prodQ P degree ps) x = (ps.map fun p => qEval p x).prod := by
  induction ps with
  | nil => exact eval_one
  | cons p ps ih => simp only [prodQ, eval_mulQ root, ih, List.map_cons, List.prod_cons]

theorem eval_inverseObs (root : eval P x = 0) {degree : Nat} {p u : QP}
    (h : inverseObs P degree p u = true) :
    qEval p x * qEval u x = 1 := by
  have hq : mulQ P degree p u = [1] :=
    of_decide_eq_true (by simpa only [inverseObs] using h)
  rw [← eval_mulQ root degree p u, hq, eval_one]

theorem eval_factorReciprocal (root : eval P x = 0) {degree : Nat}
    {pre post : List QP} {p u : QP}
    (h : inverseObs P degree (prodQ P degree (pre ++ p :: post)) u = true) :
    qEval (factorReciprocal P degree pre post u) x = (qEval p x)⁻¹ := by
  have hh := eval_inverseObs root h
  rw [eval_prodQ root, List.map_append, List.prod_append, List.map_cons, List.prod_cons] at hh
  have hp : qEval p x ≠ 0 := by
    intro h0
    simp [h0] at hh
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel₀ hp, factorReciprocal, eval_mulQ root, eval_prodQ root,
    List.map_append, List.prod_append]
  calc
    qEval p x * (((pre.map fun q => qEval q x).prod *
      (post.map fun q => qEval q x).prod) * qEval u x) =
      ((pre.map fun q => qEval q x).prod *
      (qEval p x * (post.map fun q => qEval q x).prod)) * qEval u x := by ac_rfl
    _ = 1 := hh

end
end RKResearch.Certified.IntegerPolyRootReplay.RationalResidue
