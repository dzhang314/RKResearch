module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

@[expose] public section
namespace RKResearch.Certified.RationalBallSecant

open scoped BigOperators

/-- Rational centre/radius arithmetic, with no floating point operations. -/
structure Ball where
  center : ℚ
  radius : ℚ
deriving DecidableEq

def Ball.Contains (a : Ball) (x : ℝ) : Prop :=
  |x-(a.center:ℝ)| ≤ (a.radius:ℝ)

def Ball.point (x : ℚ) : Ball := ⟨x,0⟩
def Ball.add (a b : Ball) : Ball :=
  ⟨a.center+b.center,a.radius+b.radius⟩
def Ball.neg (a : Ball) : Ball := ⟨-a.center,a.radius⟩
def Ball.mul (a b : Ball) : Ball :=
  ⟨a.center*b.center, |a.center| * b.radius + |b.center| * a.radius + a.radius*b.radius⟩
def Ball.mag (a : Ball) : ℚ := |a.center|+a.radius

theorem Ball.point_contains (x : ℚ) : (Ball.point x).Contains (x:ℝ) := by
  simp [Ball.Contains,Ball.point]

theorem Ball.add_contains {a b : Ball} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x+y) := by
  unfold Ball.Contains at *
  simp only [Ball.add,Rat.cast_add]
  rw [show x+y-((a.center:ℝ)+(b.center:ℝ))=(x-a.center)+(y-b.center) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Ball.neg_contains {a : Ball} {x : ℝ} (hx : a.Contains x) :
    a.neg.Contains (-x) := by
  unfold Ball.Contains at *
  simp only [Ball.neg,Rat.cast_neg]
  rw [show -x-(-(a.center:ℝ))=-(x-a.center) by ring,abs_neg]
  exact hx

theorem Ball.mul_contains {a b : Ball} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x*y) := by
  unfold Ball.Contains at *
  simp only [Ball.mul,Rat.cast_add,Rat.cast_mul,Rat.cast_abs]
  rw [show x*y-(a.center:ℝ)*b.center =
    (a.center:ℝ)*(y-b.center)+(b.center:ℝ)*(x-a.center)+(x-a.center)*(y-b.center) by ring]
  calc
    |(a.center:ℝ)*(y-b.center)+(b.center:ℝ)*(x-a.center)+(x-a.center)*(y-b.center)| ≤
        |(a.center:ℝ)*(y-b.center)|+|(b.center:ℝ)*(x-a.center)|+|(x-a.center)*(y-b.center)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul]
      have ha0 : 0≤(a.radius:ℝ) := (abs_nonneg _).trans hx
      have hb0 : 0≤(b.radius:ℝ) := (abs_nonneg _).trans hy
      gcongr

theorem Ball.abs_le_mag {a : Ball} {x : ℝ} (hx : a.Contains x) :
    |x| ≤ (a.mag:ℝ) := by
  unfold Ball.Contains at hx
  simp only [Ball.mag,Rat.cast_add,Rat.cast_abs]
  calc
    |x|=|(a.center:ℝ)+(x-a.center)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hx)

/-- A small expression language for polynomial systems. -/
inductive Expr (n : ℕ) where
  | const (x : ℚ)
  | var (i : Fin n)
  | add (f g : Expr n)
  | neg (f : Expr n)
  | mul (f g : Expr n)

namespace Expr

variable {n : ℕ}

instance : Add (Expr n) := ⟨Expr.add⟩
instance : Neg (Expr n) := ⟨Expr.neg⟩
instance : Sub (Expr n) := ⟨fun a b=>a + -b⟩
instance : Mul (Expr n) := ⟨Expr.mul⟩
instance : Zero (Expr n) := ⟨.const 0⟩
instance : One (Expr n) := ⟨.const 1⟩

def eval {K : Type*} [Field K] [CharZero K] (x : Fin n→K) : Expr n→K
  | .const a => a
  | .var i => x i
  | .add f g => eval x f + eval x g
  | .neg f => -eval x f
  | .mul f g => eval x f * eval x g

/-- Remove syntactic zero/one operations and fold rational constants.
Especially useful for strictly triangular tableau expressions. -/
def smartAdd : Expr n→Expr n→Expr n
  | .const a,.const b => .const (a+b)
  | .const a,g => if a=0 then g else .add (.const a) g
  | f,.const b => if b=0 then f else .add f (.const b)
  | f,g => .add f g

def smartMul : Expr n→Expr n→Expr n
  | .const a,.const b => .const (a*b)
  | .const a,g => if a=0 then .const 0 else if a=1 then g else .mul (.const a) g
  | f,.const b => if b=0 then .const 0 else if b=1 then f else .mul f (.const b)
  | f,g => .mul f g

def smartNeg : Expr n→Expr n
  | .const a => .const (-a)
  | f => .neg f

def compact : Expr n→Expr n
  | .const a => .const a
  | .var i => .var i
  | .add f g => smartAdd (compact f) (compact g)
  | .neg f => smartNeg (compact f)
  | .mul f g => smartMul (compact f) (compact g)

theorem eval_smartAdd {K : Type*} [Field K] [CharZero K]
    (x : Fin n→K) (f g : Expr n) :
    eval x (smartAdd f g)=eval x f+eval x g := by
  cases f <;> cases g <;> simp [smartAdd,eval,Rat.cast_add] <;> split <;> simp_all [eval]

theorem eval_smartMul {K : Type*} [Field K] [CharZero K]
    (x : Fin n→K) (f g : Expr n) :
    eval x (smartMul f g)=eval x f*eval x g := by
  cases f <;> cases g <;> simp [smartMul,eval,Rat.cast_mul] <;>
    split <;> (try simp_all [eval]) <;> split <;> simp_all [eval]

theorem eval_smartNeg {K : Type*} [Field K] [CharZero K]
    (x : Fin n→K) (f : Expr n) :
    eval x (smartNeg f) = -eval x f := by
  cases f <;> simp [smartNeg,eval,Rat.cast_neg]

theorem eval_compact {K : Type*} [Field K] [CharZero K]
    (x : Fin n→K) (f : Expr n) : eval x (compact f)=eval x f := by
  induction f <;> simp [compact,eval,eval_smartAdd,eval_smartMul,eval_smartNeg, *]

structure Jet (n : ℕ) where
  value : Ball
  slope : Fin n→Ball

/-- A first-order interval calculation. The slopes enclose exact
two-point divided differences, not just derivatives at a point. -/
def jet (box : Fin n→Ball) : Expr n→Jet n
  | .const a => ⟨.point a,fun _=>.point 0⟩
  | .var i => ⟨box i,fun j=>.point (if i=j then 1 else 0)⟩
  | .add f g =>
    let a:=jet box f; let b:=jet box g
    ⟨a.value.add b.value,fun i=>(a.slope i).add (b.slope i)⟩
  | .neg f =>
    let a:=jet box f
    ⟨a.value.neg,fun i=>(a.slope i).neg⟩
  | .mul f g =>
    let a:=jet box f; let b:=jet box g
    ⟨a.value.mul b.value,fun i=>(a.value.mul (b.slope i)).add ((a.slope i).mul b.value)⟩

/-- The product rule is the exact telescoping identity
f(x)g(x)-f(y)g(y)=f(x)(g(x)-g(y))+(f(x)-f(y))g(y).
It requires neither limits nor differentiability. -/
noncomputable def secant (x y : Fin n→ℝ) : Expr n→Fin n→ℝ
  | .const _,_ => 0
  | .var i,j => if i=j then 1 else 0
  | .add f g,j => secant x y f j + secant x y g j
  | .neg f,j => -secant x y f j
  | .mul f g,j => eval x f * secant x y g j + secant x y f j * eval y g

theorem value_sound (box : Fin n→Ball) (x : Fin n→ℝ) (hx : ∀ i,(box i).Contains (x i))
    (f : Expr n) : (jet box f).value.Contains (eval x f) := by
  induction f with
  | const a => exact Ball.point_contains a
  | var i => exact hx i
  | add f g hf hg => exact Ball.add_contains hf hg
  | neg f hf => exact Ball.neg_contains hf
  | mul f g hf hg => exact Ball.mul_contains hf hg

theorem secant_sound (box : Fin n→Ball) (x y : Fin n→ℝ)
    (hx : ∀ i,(box i).Contains (x i)) (hy : ∀ i,(box i).Contains (y i))
    (f : Expr n) (i : Fin n) :
    ((jet box f).slope i).Contains (secant x y f i) := by
  induction f with
  | const a => simpa [jet,secant] using Ball.point_contains 0
  | var j => by_cases h : j=i <;> simp [jet,secant,h,Ball.Contains,Ball.point]
  | add f g hf hg => exact Ball.add_contains hf hg
  | neg f hf => exact Ball.neg_contains hf
  | mul f g hf hg =>
    exact Ball.add_contains (Ball.mul_contains (value_sound box x hx f) hg)
      (Ball.mul_contains hf (value_sound box y hy g))

theorem secant_identity (x y : Fin n→ℝ) (f : Expr n) :
    eval x f - eval y f = ∑ i, secant x y f i*(x i-y i) := by
  induction f with
  | const a => simp [eval,secant]
  | var j =>
    simp [eval,secant,ite_mul]
  | add f g hf hg =>
    simp only [eval,secant,add_mul,Finset.sum_add_distrib,←hf,←hg]
    ring
  | neg f hf =>
    simp only [eval,secant,neg_mul,Finset.sum_neg_distrib,←hf]
    ring
  | mul f g hf hg =>
    simp only [eval,secant,add_mul,Finset.sum_add_distrib]
    rw [show (∑ i, eval x f*secant x y g i*(x i-y i))=
      eval x f*(∑ i,secant x y g i*(x i-y i)) by rw [Finset.mul_sum]; congr 1; funext i; ring,
      show (∑ i, secant x y f i*eval y g*(x i-y i))=
        (∑ i,secant x y f i*(x i-y i))*eval y g by rw [Finset.sum_mul]; congr 1; funext i; ring,
      ←hf,←hg]
    ring

end Expr
end RKResearch.Certified.RationalBallSecant
