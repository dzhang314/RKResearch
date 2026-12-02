module

public import RKIntegerHornerTape
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Finite integer bivariate coefficient tapes and their evaluation -/
namespace RKResearch.Certified.Arithmetic.IntegerBivariateTape

abbrev Tape := List IntegerTape.Tape

def add : Tape→Tape→Tape
  | [], q => q
  | p, [] => p
  | a::p,b::q => IntegerTape.add a b::add p q

def scale (a : IntegerTape.Tape) (p : Tape) : Tape := p.map (IntegerTape.mul a ·)

def neg (p : Tape) : Tape := scale [-1] p

def sub (p q : Tape) : Tape := add p (neg q)

def mul : Tape→Tape→Tape
  | [],_=>[]
  | a::p,q=>add (scale a q) ([]::mul p q)

def trimRows : Tape→Tape
  | []=>[]
  | a::p=>if a=[] ∧ trimRows p=[] then [] else a::trimRows p

def trim (p : Tape) : Tape := trimRows (p.map IntegerTape.trim)

def specializeYOne : Tape→IntegerTape.Tape
  | []=>[]
  | a::p=>IntegerTape.add a (specializeYOne p)

def evaluate {R : Type*} [CommRing R] (x y : R) : Tape→R
  | []=>0
  | a::p=>IntegerTape.evaluate x a+y*evaluate x y p

variable {R : Type*} [CommRing R]

@[simp] theorem evaluate_nil (x y : R) : evaluate x y []=0 := rfl

@[simp] theorem evaluate_cons (x y : R) (a : IntegerTape.Tape) (p : Tape) :
    evaluate x y (a::p)=IntegerTape.evaluate x a+y*evaluate x y p := rfl

@[simp] theorem evaluate_constant (x y : R) (a : IntegerTape.Tape) :
    evaluate x y [a]=IntegerTape.evaluate x a := by
  simp only [evaluate_cons,evaluate_nil,mul_zero,add_zero]

@[simp] theorem evaluate_add (x y : R) (p q : Tape) :
    evaluate x y (add p q)=evaluate x y p+evaluate x y q := by
  induction p generalizing q with
  | nil=>simp only [add,evaluate_nil,zero_add]
  | cons a p ih=>
    cases q with
    | nil=>simp only [add,evaluate_nil,add_zero]
    | cons b q=>
      simp only [add,evaluate_cons,IntegerTape.evaluate_add,ih]
      ring

@[simp] theorem evaluate_scale (x y : R) (a : IntegerTape.Tape) (p : Tape) :
    evaluate x y (scale a p)=IntegerTape.evaluate x a*evaluate x y p := by
  induction p with
  | nil=>simp only [scale,List.map_nil,evaluate_nil,mul_zero]
  | cons b p ih=>
    change evaluate x y (IntegerTape.mul a b::scale a p)=_
    simp only [evaluate_cons,IntegerTape.evaluate_mul,ih]
    ring

@[simp] theorem evaluate_neg (x y : R) (p : Tape) : evaluate x y (neg p)=-evaluate x y p := by
  rw [neg,evaluate_scale,IntegerTape.evaluate_constant,Int.cast_neg,Int.cast_one,neg_one_mul]

@[simp] theorem evaluate_sub (x y : R) (p q : Tape) :
    evaluate x y (sub p q)=evaluate x y p-evaluate x y q := by
  rw [sub,evaluate_add,evaluate_neg,sub_eq_add_neg]

@[simp] theorem evaluate_mul (x y : R) (p q : Tape) :
    evaluate x y (mul p q)=evaluate x y p*evaluate x y q := by
  induction p with
  | nil=>simp only [mul,evaluate_nil,zero_mul]
  | cons a p ih=>
    simp only [mul,evaluate_add,evaluate_scale,evaluate_cons,IntegerTape.evaluate_nil,zero_add,ih]
    ring

private theorem evaluate_trimRows (x y : R) (p : Tape) :
    evaluate x y (trimRows p)=evaluate x y p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    by_cases h : a=[] ∧ trimRows p=[]
    · rw [trimRows,if_pos h,evaluate_nil,evaluate_cons,h.1,IntegerTape.evaluate_nil,
        ←ih,h.2,evaluate_nil,mul_zero,add_zero]
    · rw [trimRows,if_neg h,evaluate_cons,evaluate_cons,ih]

@[simp] theorem evaluate_trim (x y : R) (p : Tape) :
    evaluate x y (trim p)=evaluate x y p := by
  rw [trim,evaluate_trimRows]
  induction p with
  | nil=>rfl
  | cons a p ih=>
    simp only [List.map_cons,evaluate_cons,IntegerTape.evaluate_trim,ih]

@[simp] theorem evaluate_specializeYOne (x : R) (p : Tape) :
    IntegerTape.evaluate x (specializeYOne p)=evaluate x 1 p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    simp only [specializeYOne,IntegerTape.evaluate_add,evaluate_cons,one_mul,ih]

#print axioms evaluate_add
#print axioms evaluate_mul
#print axioms evaluate_trim
#print axioms evaluate_specializeYOne

end RKResearch.Certified.Arithmetic.IntegerBivariateTape
