module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A small exact coefficient tape with generic Horner semantics

The lists and operations here are executable integer data. Kernel
checks of equality of such lists can be transported into any
commutative ring by the evaluation laws, without sampling its elements. -/
namespace RKResearch.Certified.Arithmetic.IntegerTape

abbrev Tape := List ℤ

def add : Tape → Tape → Tape
  | [],g=>g
  | f,[]=>f
  | a::f,b::g=>(a+b)::add f g

def scale (a : ℤ) (f : Tape) : Tape := f.map (a*·)

def neg (f : Tape) : Tape := scale (-1) f
def sub (f g : Tape) : Tape := add f (neg g)

def mul : Tape → Tape → Tape
  | [],_=>[]
  | a::f,g=>add (scale a g) (0::mul f g)

def trim : Tape → Tape
  | []=>[]
  | a::f=>if a=0 ∧ trim f=[] then [] else a::trim f

def evaluate {R : Type*} [CommRing R] (x : R) : Tape → R
  | []=>0
  | a::f=>(a:R)+x*evaluate x f

variable {R : Type*} [CommRing R]

@[simp] theorem evaluate_nil (x : R) : evaluate x []=0 := rfl
@[simp] theorem evaluate_cons (x : R) (a : ℤ) (f : Tape) :
    evaluate x (a::f)=(a:R)+x*evaluate x f := rfl

@[simp] theorem evaluate_constant (x : R) (a : ℤ) : evaluate x [a]=(a:R) := by
  simp only [evaluate_cons,evaluate_nil,mul_zero,add_zero]

@[simp] theorem evaluate_add (x : R) (f g : Tape) :
    evaluate x (add f g)=evaluate x f+evaluate x g := by
  induction f generalizing g with
  | nil => simp only [add,evaluate_nil,zero_add]
  | cons a p ih =>
    cases g with
    | nil => simp only [add,evaluate_nil,add_zero]
    | cons b q =>
      simp only [add,evaluate_cons,Int.cast_add,ih]
      ring

@[simp] theorem evaluate_scale (x : R) (a : ℤ) (f : Tape) :
    evaluate x (scale a f)=(a:R)*evaluate x f := by
  induction f with
  | nil => simp only [scale,List.map_nil,evaluate_nil,mul_zero]
  | cons b f ih =>
    rw [show scale a (b::f)=(a*b)::scale a f from rfl]
    simp only [evaluate_cons,Int.cast_mul,ih]
    ring

@[simp] theorem evaluate_neg (x : R) (f : Tape) : evaluate x (neg f)= -evaluate x f := by
  rw [neg,evaluate_scale,Int.cast_neg,Int.cast_one,neg_one_mul]

@[simp] theorem evaluate_sub (x : R) (f g : Tape) :
    evaluate x (sub f g)=evaluate x f-evaluate x g := by
  rw [sub,evaluate_add,evaluate_neg,sub_eq_add_neg]

@[simp] theorem evaluate_mul (x : R) (f g : Tape) :
    evaluate x (mul f g)=evaluate x f*evaluate x g := by
  induction f with
  | nil => simp only [mul,evaluate_nil,zero_mul]
  | cons a p ih =>
    simp only [mul,evaluate_add,evaluate_scale,evaluate_cons,Int.cast_zero,zero_add,ih]
    ring

@[simp] theorem evaluate_trim (x : R) (f : Tape) : evaluate x (trim f)=evaluate x f := by
  induction f with
  | nil => rfl
  | cons a p ih =>
    by_cases h : a=0 ∧ trim p=[]
    · rw [trim,if_pos h,evaluate_nil,evaluate_cons,h.1,Int.cast_zero,←ih,h.2,
        evaluate_nil,mul_zero,add_zero]
    · rw [trim,if_neg h,evaluate_cons,evaluate_cons,ih]

#print axioms evaluate_add
#print axioms evaluate_mul
#print axioms evaluate_trim

end RKResearch.Certified.Arithmetic.IntegerTape
