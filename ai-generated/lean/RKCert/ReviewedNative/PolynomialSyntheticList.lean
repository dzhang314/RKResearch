module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.PolynomialSyntheticList
open Polynomial

/-- Ordinary coefficient arithmetic, listed in ascending powers. -/
def plus {R : Type*} [Add R] : List R→List R→List R
  | [],q=>q
  | p,[]=>p
  | a::p,b::q=>(a+b)::plus p q

def scale {R : Type*} [Mul R] (a : R) (p : List R) : List R := p.map (a*·)
def minus {R : Type*} [Add R] [Mul R] [Neg R] [OfNat R 1] (p q : List R) := plus p (scale (-1) q)

def times {R : Type*} [Add R] [Mul R] [OfNat R 0] : List R→List R→List R
  | [],_=>[]
  | a::p,q=>plus (scale a q) (0::times p q)

/-- Synthetic division by X-a with no divisions in the coefficient ring. -/
def cut {R : Type*} [Add R] [Mul R] (a : R) : List R→List R
  | []=>[]
  | _::p=>plus p (scale a (cut a p))

def read {R : Type*} [Semiring R] (x : R) : List R→R
  | []=>0
  | a::p=>a+x*read x p

variable {R : Type*} [CommRing R]
noncomputable def poly : List R→R[X]
  | []=>0
  | a::p=>C a+X*poly p

theorem poly_eval (x : R) (f : List R) : (poly f).eval x=read x f := by
  induction f <;> simp_all only [poly,read,eval_zero,eval_add,eval_mul,eval_X,eval_C]

theorem poly_plus (p q : List R) : poly (plus p q)=poly p+poly q := by
  induction p generalizing q with
  | nil=>simp only [plus,poly,zero_add]
  | cons a p ih =>
    cases q with
    | nil=>simp only [plus,poly,add_zero]
    | cons b q=>simp only [plus,poly,C_add,ih];ring

theorem poly_scale (a : R) (p : List R) : poly (scale a p)=C a*poly p := by
  induction p with
  | nil=>simp only [scale,List.map_nil,poly,mul_zero]
  | cons b p ih=>
    simp only [scale,List.map_cons,poly,C_mul,show poly (List.map (a*·) p)=C a*poly p from ih]
    ring

theorem poly_minus (p q : List R) : poly (minus p q)=poly p-poly q := by
  rw [minus,poly_plus,poly_scale,C_neg,C_1,neg_one_mul,sub_eq_add_neg]

theorem poly_times (p q : List R) : poly (times p q)=poly p*poly q := by
  induction p with
  | nil=>simp only [times,poly,zero_mul]
  | cons a p ih=>
    simp only [times,poly_plus,poly_scale,poly,C_0,zero_add,ih]
    ring

theorem poly_remainder (a : R) (p : List R) :
    C ((poly p).eval a)+(X-C a)*poly (cut a p)=poly p := by
  induction p with
  | nil=>simp only [poly,cut,eval_zero,C_0,mul_zero,add_zero]
  | cons b p ih =>
    simp only [poly,cut,poly_plus,poly_scale,eval_add,eval_mul,eval_C,eval_X,C_add,C_mul]
    linear_combination (C a)*ih

theorem poly_cut [Nontrivial R] (a : R) (p : List R) :
    poly (cut a p)=poly p /ₘ (X-C a) := by
  exact (div_modByMonic_unique (poly (cut a p)) (C ((poly p).eval a))
    (monic_X_sub_C a) ⟨poly_remainder a p,by rw [degree_X_sub_C]; exact degree_C_lt⟩).1.symm

theorem map_plus {A B : Type*} [Semiring A] [Semiring B] (f : A→+*B) (p q : List A) :
    (plus p q).map f=plus (p.map f) (q.map f) := by
  induction p generalizing q with
  | nil=>rfl
  | cons a p ih=>
    cases q <;> simp_all only [plus,List.map_cons,List.map_nil,map_add]

theorem map_scale {A B : Type*} [Semiring A] [Semiring B] (f : A→+*B) (a : A) (p : List A) :
    (scale a p).map f=scale (f a) (p.map f) := by
  induction p <;> simp_all only [scale,List.map_nil,List.map_cons,map_mul]

theorem map_cut {A B : Type*} [Semiring A] [Semiring B] (f : A→+*B) (a : A) (p : List A) :
    (cut a p).map f=cut (f a) (p.map f) := by
  induction p <;> simp_all only [cut,List.map_nil,List.map_cons,map_plus,map_scale]

section MapOperations
variable {A B : Type*} [Add A] [Mul A] [Add B] [Mul B]
variable (f : A→B)

omit [Mul A] [Mul B] in
/-- Source expressions need not form a ring; only their realized
addition and multiplication need agree with the target operations. -/
theorem map_plus_of (ha : ∀x y : A,f (x+y)=f x+f y) (p q : List A) : (plus p q).map f=plus (p.map f) (q.map f) := by
  induction p generalizing q with
  | nil=>rfl
  | cons a p ih=>
    cases q <;> simp_all only [plus,List.map_cons,List.map_nil]

omit [Add A] [Add B] in
theorem map_scale_of (hm : ∀x y : A,f (x*y)=f x*f y) (a : A) (p : List A) : (scale a p).map f=scale (f a) (p.map f) := by
  induction p <;> simp_all only [scale,List.map_nil,List.map_cons]

theorem map_cut_of (ha : ∀x y : A,f (x+y)=f x+f y)
    (hm : ∀x y : A,f (x*y)=f x*f y) (a : A) (p : List A) : (cut a p).map f=cut (f a) (p.map f) := by
  induction p <;> simp_all only [cut,List.map_nil,List.map_cons,map_plus_of f ha,map_scale_of f hm]

variable [OfNat A 0] [OfNat B 0]
theorem map_times_of (ha : ∀x y : A,f (x+y)=f x+f y)
    (hm : ∀x y : A,f (x*y)=f x*f y) (zero : f 0=0) (p q : List A) :
    (times p q).map f=times (p.map f) (q.map f) := by
  induction p <;> simp_all only [times,List.map_nil,List.map_cons,map_plus_of f ha,map_scale_of f hm]

end MapOperations

end RKResearch.Certified.PolynomialSyntheticList
