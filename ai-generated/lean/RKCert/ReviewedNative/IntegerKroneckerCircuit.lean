module

public import RKCert.ReviewedNative.IntegerPackedExprEquality
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.GroupWithZero.Divisibility
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! A circuit in two variables. Univariate integer-polynomial leaves use
the first variable. The coefficient bound is computed before evaluating
either variable, so it does not depend on the stride. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Kronecker

inductive Circuit where
  | atom (p : ZP)
  | y
  | add (p q : Circuit)
  | sub (p q : Circuit)
  | mul (p q : Circuit)

def value {R : Type*} [CommRing R] (x y : R) : Circuit → R
  | .atom p => eval p x
  | .y => y
  | .add p q => value x y p + value x y q
  | .sub p q => value x y p - value x y q
  | .mul p q => value x y p * value x y q

def magnitude : Circuit → ℕ
  | .atom p => Packing.norm p
  | .y => 1
  | .add p q | .sub p q => magnitude p + magnitude q
  | .mul p q => magnitude p * magnitude q

def xDegree : Circuit → ℕ
  | .atom p => p.length-1
  | .y => 0
  | .add p q | .sub p q => max (xDegree p) (xDegree q)
  | .mul p q => xDegree p + xDegree q

def substitute (m : ℕ) : Circuit → Packing.Expr
  | .atom p => .atom p
  | .y => .atom (shift [1] m)
  | .add p q => .plus (substitute m p) (substitute m q)
  | .sub p q => .minus (substitute m p) (substitute m q)
  | .mul p q => .times (substitute m p) (substitute m q)

theorem value_substitute {R : Type*} [CommRing R] (x : R) (m : ℕ) (p : Circuit) :
    Packing.read x (substitute m p)=value x (x^m) p := by
  induction p <;> simp_all [substitute,Packing.read,value,eval_shift,eval]

theorem norm_shift (p : ZP) (m : ℕ) : Packing.norm (shift p m)=Packing.norm p := by
  induction m with
  | zero => rfl
  | succ m ih => simpa only [shift,Packing.norm,List.map_cons,List.sum_cons,Int.natAbs_zero,
      Nat.zero_add] using ih

theorem bound_substitute (m : ℕ) (p : Circuit) : Packing.bound (substitute m p)=magnitude p := by
  induction p <;> simp_all only [substitute,Packing.bound,magnitude,norm_shift]; rfl

theorem map_horner {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (p : ZP) :
    f (eval p x)=eval p (f x) := by
  induction p with
  | nil => exact map_zero f
  | cons a p ih => simp only [eval,map_add,map_intCast,map_mul,ih]

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) (p : Circuit) :
    f (value x y p)=value (f x) (f y) p := by
  induction p <;> simp_all only [value,map_horner,map_add,map_sub,map_mul]

theorem second_congr {R : Type*} [CommRing R] (x a b : R) (p : Circuit) :
    a-b ∣ value x a p-value x b p := by
  induction p with
  | atom p => simp only [value,sub_self,dvd_zero]
  | y => exact dvd_refl _
  | add p q hp hq =>
    change _ ∣ (_ + _) - (_ + _)
    rw [add_sub_add_comm]
    exact dvd_add hp hq
  | sub p q hp hq =>
    change _ ∣ (_ - _) - (_ - _)
    rw [sub_sub_sub_comm]
    exact dvd_sub hp hq
  | mul p q hp hq => exact dvd_mul_sub_mul hp hq

end RKResearch.Certified.IntegerPolyRootReplay.Kronecker
