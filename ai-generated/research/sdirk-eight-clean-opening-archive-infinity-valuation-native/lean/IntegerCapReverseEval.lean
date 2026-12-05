module

public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reverse a coefficient list at a fixed cap, padding omitted high
coefficients by zero, with no division in the list evaluator. -/
namespace RKResearch.Certified.IntegerPolyRootReplay

def capReverse : ℕ→ZP→ZP
  | 0,p => [p.headD 0]
  | d+1,p => capReverse d p.tail++[p.headD 0]

theorem capReverse_length (d : ℕ) (p : ZP) :
    (capReverse d p).length=d+1 := by
  induction d generalizing p with
  | zero=>rfl
  | succ d ih=>
    change (capReverse d p.tail++[p.headD 0]).length=d+1+1
    rw [List.length_append,ih]
    rfl

variable {R : Type*} [CommRing R]

private theorem eval_append_last (p : ZP) (a : ℤ) (x : R) :
    eval (p++[a]) x=eval p x+x^p.length*(a:R) := by
  induction p with
  | nil=>simp [eval]
  | cons b p ih=>
    simp only [List.cons_append,eval,List.length_cons,ih,pow_succ]
    ring

/-- The first term of the padded reversal is the original
coefficient at the specified cap, whether present or zero. -/
theorem capReverse_eval_zero (d : ℕ) (p : ZP) :
    eval (capReverse d p) (0:R)=(p.getD d 0:R) := by
  induction d generalizing p with
  | zero=>cases p <;> simp [capReverse,eval]
  | succ d ih=>
    have read : p.tail.getD d 0=p.getD (d+1) 0 := by cases p <;> rfl
    rw [capReverse,eval_append_last,capReverse_length,zero_pow (Nat.succ_ne_zero d),
      zero_mul,add_zero,ih,read]

/-- If x*g=1 and the original list fits its cap, the reversed
evaluation is precisely x^d times the original evaluation. -/
theorem capReverse_eval (x g : R) (inverse : x*g=1)
    (d : ℕ) (p : ZP) (cap : p.length≤d+1) :
    eval (capReverse d p) x=x^d*eval p g := by
  induction d generalizing p with
  | zero=>
    cases p with
    | nil=>simp [capReverse,eval]
    | cons a q=>
      have len : q.length=0 := Nat.le_antisymm (Nat.le_of_succ_le_succ cap) (Nat.zero_le _)
      have empty : q=[] := List.length_eq_zero_iff.mp len
      subst q
      simp [capReverse,eval]
  | succ d ih=>
    cases p with
    | nil=>
      change eval (capReverse d ([]:ZP)++[0]) x=x^(d+1)*eval [] g
      rw [eval_append_last,ih [] (by simp)]
      simp [eval]
    | cons a q=>
      have bound : q.length≤d+1 := by
        simpa only [List.length_cons,Nat.succ_le_succ_iff] using cap
      change eval (capReverse d q++[a]) x=x^(d+1)*((a:R)+g*eval q g)
      rw [eval_append_last,capReverse_length,ih q bound]
      simp only [pow_succ]
      calc
        _=x^d*(x*g)*eval q g+x^d*x*(a:R) := by rw [inverse,mul_one]
        _=_ := by ring

end RKResearch.Certified.IntegerPolyRootReplay
