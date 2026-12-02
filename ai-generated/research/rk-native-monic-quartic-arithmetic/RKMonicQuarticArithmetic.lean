module

public import RKIntegerHornerTape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-! # Portable degree-four quotient arithmetic with exact common-root semantics

The determinant formula is executable with integer polynomial
coefficient lists. The ring interpretation is proven separately:
a true root gives literal evaluation rows, including a nonzero
leading coordinate 1 in the null column. -/
namespace RKResearch.Certified.Arithmetic.Quartic

open scoped Matrix
open IntegerTape

structure Ops (α : Type*) where
  add : α→α→α
  sub : α→α→α
  mul : α→α→α
  neg : α→α

def ringOps (R : Type*) [Ring R] : Ops R := ⟨(·+·),(·-·),(·*·),Neg.neg⟩

def tapeOps : Ops Tape := ⟨IntegerTape.add,IntegerTape.sub,IntegerTape.mul,IntegerTape.neg⟩

structure Preserves {α β : Type*} (o : Ops α) (p : Ops β) (φ : α→β) : Prop where
  add : ∀ a b,φ (o.add a b)=p.add (φ a) (φ b)
  sub : ∀ a b,φ (o.sub a b)=p.sub (φ a) (φ b)
  mul : ∀ a b,φ (o.mul a b)=p.mul (φ a) (φ b)
  neg : ∀ a,φ (o.neg a)=p.neg (φ a)

theorem tape_evaluation_preserves {R : Type*} [CommRing R] (x : R) :
    Preserves tapeOps (ringOps R) (evaluate x) :=
  ⟨evaluate_add x,evaluate_sub x,evaluate_mul x,evaluate_neg x⟩

abbrev V (α : Type*) := Fin 4→α

/-- Multiplication by the indeterminate modulo the quartic with
lower coefficients f and leading coefficient one. -/
def shift (o : Ops α) (f b : V α) : V α :=
  ![o.neg (o.mul (f 0) (b 3)),o.sub (b 0) (o.mul (f 1) (b 3)),
    o.sub (b 1) (o.mul (f 2) (b 3)),o.sub (b 2) (o.mul (f 3) (b 3))]

/-- Product represented by its first four coefficients after
monic quartic reduction. No inversion is used. -/
def quotientMul (o : Ops α) (f a b : V α) : V α :=
  let b1 := shift o f b
  let b2 := shift o f b1
  let b3 := shift o f b2
  fun i=>o.add (o.add (o.mul (a 0) (b i)) (o.mul (a 1) (b1 i)))
    (o.add (o.mul (a 2) (b2 i)) (o.mul (a 3) (b3 i)))

def quotientOps (o : Ops α) (f : V α) : Ops (V α) :=
  ⟨fun a b i=>o.add (a i) (b i),fun a b i=>o.sub (a i) (b i),
    quotientMul o f,fun a i=>o.neg (a i)⟩

def det3 (o : Ops α) (a b c : Fin 3→α) : α :=
  o.add (o.sub
    (o.mul (a 0) (o.sub (o.mul (b 1) (c 2)) (o.mul (b 2) (c 1))))
    (o.mul (a 1) (o.sub (o.mul (b 0) (c 2)) (o.mul (b 2) (c 0)))))
    (o.mul (a 2) (o.sub (o.mul (b 0) (c 1)) (o.mul (b 1) (c 0))))

def det4 (o : Ops α) (a b c d : V α) : α :=
  let tail (v : V α) : Fin 3→α := fun i=>v i.succ
  o.add
    (o.sub (o.mul (a 0) (det3 o (tail b) (tail c) (tail d)))
      (o.mul (b 0) (det3 o (tail a) (tail c) (tail d))))
    (o.sub (o.mul (c 0) (det3 o (tail a) (tail b) (tail d)))
      (o.mul (d 0) (det3 o (tail a) (tail b) (tail c))))

def quarticNorm (o : Ops α) (f g : V α) : α :=
  let a := shift o f g
  let b := shift o f a
  let c := shift o f b
  det4 o g a b c

def value {R : Type*} [Ring R] (v : R) (p : V R) : R :=
  p 0+p 1*v+p 2*v^2+p 3*v^3

def monicValue {R : Type*} [Ring R] (v : R) (f : V R) : R := v^4+value v f

theorem map_shift {α β : Type*} {o : Ops α} {p : Ops β} {φ : α→β}
    (h : Preserves o p φ) (f b : V α) :
    φ ∘ shift o f b=shift p (φ ∘ f) (φ ∘ b) := by
  funext j
  fin_cases j
  · change φ (o.neg (o.mul (f 0) (b 3)))=p.neg (p.mul (φ (f 0)) (φ (b 3)))
    rw [h.neg,h.mul]
  · change φ (o.sub (b 0) (o.mul (f 1) (b 3)))=
      p.sub (φ (b 0)) (p.mul (φ (f 1)) (φ (b 3)))
    rw [h.sub,h.mul]
  · change φ (o.sub (b 1) (o.mul (f 2) (b 3)))=
      p.sub (φ (b 1)) (p.mul (φ (f 2)) (φ (b 3)))
    rw [h.sub,h.mul]
  · change φ (o.sub (b 2) (o.mul (f 3) (b 3)))=
      p.sub (φ (b 2)) (p.mul (φ (f 3)) (φ (b 3)))
    rw [h.sub,h.mul]

theorem map_quotient_mul {α β : Type*} {o : Ops α} {p : Ops β} {φ : α→β}
    (h : Preserves o p φ) (f a b : V α) :
    φ ∘ quotientMul o f a b=quotientMul p (φ ∘ f) (φ ∘ a) (φ ∘ b) := by
  funext i
  simp only [quotientMul,Function.comp_apply,h.add,h.mul]
  have e (w : V α) (j : Fin 4) := congrFun (map_shift h f w) j
  simp only [Function.comp_apply] at e
  simp only [e,map_shift h]

theorem map_quotient_ops {α β : Type*} {o : Ops α} {p : Ops β} {φ : α→β}
    (h : Preserves o p φ) (f : V α) :
    Preserves (quotientOps o f) (quotientOps p (φ ∘ f)) (fun a=>φ ∘ a) := by
  refine ⟨fun a b=>?_,fun a b=>?_,map_quotient_mul h f,fun a=>?_⟩
  · funext i; exact h.add (a i) (b i)
  · funext i; exact h.sub (a i) (b i)
  · funext i; exact h.neg (a i)

theorem map_det3 {α β : Type*} {o : Ops α} {p : Ops β} {φ : α→β}
    (h : Preserves o p φ) (a b c : Fin 3→α) :
    φ (det3 o a b c)=det3 p (φ ∘ a) (φ ∘ b) (φ ∘ c) := by
  simp only [det3,Function.comp_apply,h.add,h.sub,h.mul]

theorem map_det4 {α β : Type*} {o : Ops α} {p : Ops β} {φ : α→β}
    (h : Preserves o p φ) (a b c d : V α) :
    φ (det4 o a b c d)=det4 p (φ ∘ a) (φ ∘ b) (φ ∘ c) (φ ∘ d) := by
  simp only [det4,h.add,h.sub,h.mul,map_det3 h,Function.comp_apply] <;> rfl

theorem map_quartic_norm {α β : Type*} {o : Ops α} {p : Ops β} {φ : α→β}
    (h : Preserves o p φ) (f g : V α) :
    φ (quarticNorm o f g)=quarticNorm p (φ ∘ f) (φ ∘ g) := by
  simp only [quarticNorm,map_det4 h,map_shift h]

variable {R : Type*} [CommRing R]

theorem value_shift {v : R} {f : V R} (root : monicValue v f=0) (g : V R) :
    value v (shift (ringOps R) f g)=v*value v g := by
  change -(f 0*g 3)+(g 0-f 1*g 3)*v+(g 1-f 2*g 3)*v^2+(g 2-f 3*g 3)*v^3=
    v*(g 0+g 1*v+g 2*v^2+g 3*v^3)
  unfold monicValue value at root
  linear_combination -(g 3)*root

theorem value_quotient_preserves {v : R} {f : V R} (root : monicValue v f=0) :
    Preserves (quotientOps (ringOps R) f) (ringOps R) (value v) := by
  refine ⟨fun a b=>?_,fun a b=>?_,fun a b=>?_,fun a=>?_⟩
  · simp only [value,quotientOps,ringOps]; ring
  · simp only [value,quotientOps,ringOps]; ring
  · change value v (quotientMul (ringOps R) f a b)=value v a*value v b
    let b1 := shift (ringOps R) f b
    let b2 := shift (ringOps R) f b1
    let b3 := shift (ringOps R) f b2
    have e1 : value v b1=v*value v b := value_shift root b
    have e2 : value v b2=v*value v b1 := value_shift root b1
    have e3 : value v b3=v*value v b2 := value_shift root b2
    have dist : value v (quotientMul (ringOps R) f a b)=
        a 0*value v b+a 1*value v b1+a 2*value v b2+a 3*value v b3 := by
      change value v (fun i=>(a 0*b i+a 1*b1 i)+(a 2*b2 i+a 3*b3 i))=_
      simp only [value]
      ring
    rw [dist,e3,e2,e1]
    simp only [value]
    ring
  · simp only [value,quotientOps,ringOps]; ring

private theorem det4_zero_of_values {v : R} {a b c d : V R}
    (ha : value v a=0) (hb : value v b=0) (hc : value v c=0) (hd : value v d=0) :
    det4 (ringOps R) a b c d=0 := by
  let tail (w : V R) : Fin 3→R := fun i=>w i.succ
  have e : det4 (ringOps R) a b c d =
      det3 (ringOps R) (tail b) (tail c) (tail d)*value v a-
      det3 (ringOps R) (tail a) (tail c) (tail d)*value v b+
      det3 (ringOps R) (tail a) (tail b) (tail d)*value v c-
      det3 (ringOps R) (tail a) (tail b) (tail c)*value v d := by
    have i0 : (0:Fin 3).succ=(1:Fin 4) := rfl
    have i1 : (1:Fin 3).succ=(2:Fin 4) := rfl
    have i2 : (2:Fin 3).succ=(3:Fin 4) := rfl
    simp only [det4,det3,value,tail,ringOps,i0,i1,i2]
    ring
  rw [e,ha,hb,hc,hd]
  simp only [mul_zero,sub_zero,add_zero]

/-- A common true root of the monic quartic and a reduced
degree-three vector forces its portable quotient norm to vanish. -/
theorem quartic_norm_zero_of_common_root {v : R} {f g : V R}
    (root : monicValue v f=0) (zero : value v g=0) :
    quarticNorm (ringOps R) f g=0 := by
  unfold quarticNorm
  apply det4_zero_of_values zero <;> simp only [value_shift root,zero,mul_zero]

#print axioms map_quartic_norm
#print axioms value_quotient_preserves
#print axioms quartic_norm_zero_of_common_root

end RKResearch.Certified.Arithmetic.Quartic
