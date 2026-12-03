module

public import RKCert.ReviewedNative.IntegerPackedExprEquality
import Mathlib.Tactic.Ring

@[expose] public section

/-! A bounded interpolation certificate for polynomials in two variables:
the outer coefficient list is literal, and each inner identity is checked
by the existing proved integer packing theorem. -/

namespace RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate

abbrev Outer := List Expr

def value {K : Type*} [CommRing K] (x y : K) : Outer → K
  | [] => 0
  | a::p => read x a + y*value x y p

def plus : Outer → Outer → Outer
  | [], b => b
  | a, [] => a
  | x::a,y::b => .plus x y :: plus a b

def times (a : Expr) (p : Outer) := p.map (fun q => Expr.times a q)

def shiftY (p : Outer) : ℕ → Outer
  | 0 => p
  | n+1 => .atom [] :: shiftY p n

structure Multiple (ι : Type*) where
  coefficient : ZP
  exponent : Nat
  index : ι

def combine {ι : Type*} (rows : ι → Outer) : List (Multiple ι) → Outer
  | [] => []
  | t::ts => plus (times (.atom t.coefficient) (shiftY (rows t.index) t.exponent)) (combine rows ts)

def equalsConstant (base : Nat) (p : Outer) (z : Expr) : Bool :=
  match p with
  | [] => equalCheck base (.atom []) z
  | a::q => equalCheck base a z && q.all (fun e => equalCheck base e (.atom []))

variable {K : Type*} [CommRing K]

theorem value_plus (x y : K) (p q : Outer) :
    value x y (plus p q) = value x y p + value x y q := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,value]
    | cons b q =>
      simp only [plus,value,read,ih]
      ring

theorem value_times (x y : K) (a : Expr) (p : Outer) :
    value x y (times a p) = read x a * value x y p := by
  induction p with
  | nil => simp [times,value]
  | cons e p ih =>
    change read x a * read x e + y * value x y (times a p) =
      read x a * (read x e + y * value x y p)
    rw [ih]
    ring

theorem value_shiftY (x y : K) (p : Outer) (n : Nat) :
    value x y (shiftY p n) = y^n * value x y p := by
  induction n with
  | zero => simp [shiftY]
  | succ n ih =>
    change 0+y*value x y (shiftY p n) = _
    rw [zero_add,ih,pow_succ]
    ring

theorem combine_vanishes {ι : Type*} (x y : K) (rows : ι → Outer) (c : List (Multiple ι))
    (common : ∀ i, value x y (rows i)=0) : value x y (combine rows c) = 0 := by
  induction c with
  | nil => rfl
  | cons t ts ih =>
    rw [combine,value_plus,value_times,value_shiftY,common,mul_zero,mul_zero,ih,zero_add]

private theorem tail_vanishes (x y : K) (base : Nat) (p : Outer)
    (h : p.all (fun e => equalCheck base e (.atom [])) = true) : value x y p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp h
    have e : read x a = 0 := eq_of_packed x ha
    rw [value,e,ih hp,mul_zero,zero_add]

theorem value_of_checked (x y : K) (base : Nat) (p : Outer) (z : Expr)
    (h : equalsConstant base p z = true) : value x y p = read x z := by
  cases p with
  | nil => exact eq_of_packed x h
  | cons a p =>
    obtain ⟨h0,hp⟩ := Bool.and_eq_true_iff.mp h
    rw [value,eq_of_packed x h0,tail_vanishes x y base p hp,mul_zero,add_zero]

theorem projected_zero {ι : Type*} (x y : K) (rows : ι → Outer) (c : List (Multiple ι))
    (common : ∀ i, value x y (rows i)=0) (z : Expr) {base : Nat}
    (cert : equalsConstant base (combine rows c) z = true) : read x z = 0 :=
  (value_of_checked x y base (combine rows c) z cert).symm.trans (combine_vanishes x y rows c common)

end RKResearch.Certified.IntegerPolyRootReplay.Packing.Bivariate
