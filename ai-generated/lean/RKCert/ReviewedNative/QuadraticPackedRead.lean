module

public import RKCert.ReviewedNative.IntegerPackedQuotientDecode
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
/-! Rational, two-coordinate arithmetic at an original triangular pair of
roots. A packed divisibility check can replace a large expression by an
independent reduced representative without changing its specialization. -/
namespace RKResearch.Certified.QuadraticPackedRead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

structure Law where
  n : ℕ
  s : ZP
  p : ZP
  pos : 0<n

structure Form where
  n : ℕ
  a : Expr
  b : Expr
  pos : 0<n

def atom (k : ℕ) (a b : ZP) : Form:=⟨k+1,.atom a,.atom b,Nat.zero_lt_succ _⟩
def castP (a : ZP) : Form:=atom 0 a []
def plus (x y : Form) : Form:=
  ⟨x.n*y.n,.plus (.coeff y.n x.a) (.coeff x.n y.a),
    .plus (.coeff y.n x.b) (.coeff x.n y.b),Nat.mul_pos x.pos y.pos⟩
def minus (x y : Form) : Form:=
  ⟨x.n*y.n,.minus (.coeff y.n x.a) (.coeff x.n y.a),
    .minus (.coeff y.n x.b) (.coeff x.n y.b),Nat.mul_pos x.pos y.pos⟩
def smul (k : ℤ) (x : Form) : Form:=⟨x.n,.coeff k x.a,.coeff k x.b,x.pos⟩
def prod (L : Law) (x y : Form) : Form:=
  let cross:=Expr.times x.b y.b
  ⟨L.n*(x.n*y.n),.plus (.coeff L.n (.times x.a y.a)) (.times (.atom L.p) cross),
    .plus (.coeff L.n (.plus (.times x.a y.b) (.times x.b y.a))) (.times (.atom L.s) cross),
    Nat.mul_pos L.pos (Nat.mul_pos x.pos y.pos)⟩

variable {K : Type*} [Field K] [CharZero K]

def holds (L : Law) (g z : K) : Prop:=(L.n:K)*z^2=eval L.s g*z+eval L.p g
def val (x : Form) (g z : K) : K:=(Packing.read g x.a+z*Packing.read g x.b)/(x.n:K)

theorem den_nz (x : Form) : (x.n:K)≠0 :=Nat.cast_ne_zero.mpr (Nat.ne_of_gt x.pos)

omit [CharZero K] in
theorem castP_val (a : ZP) (g z : K) : val (castP a) g z=eval a g := by
  simp [val,castP,atom,Packing.read,eval]

theorem plus_val (x y : Form) (g z : K) : val (plus x y) g z=val x g z+val y g z := by
  simp only [val,plus,Packing.read,Int.cast_natCast,Nat.cast_mul]
  field_simp [den_nz (K:=K) x,den_nz (K:=K) y]
  ring

theorem minus_val (x y : Form) (g z : K) : val (minus x y) g z=val x g z-val y g z := by
  simp only [val,minus,Packing.read,Int.cast_natCast,Nat.cast_mul]
  field_simp [den_nz (K:=K) x,den_nz (K:=K) y]
  ring

theorem smul_val (k : ℤ) (x : Form) (g z : K) : val (smul k x) g z=(k:K)*val x g z := by
  simp only [val,smul,Packing.read]
  ring

theorem prod_val (L : Law) (x y : Form) (g z : K) (h : holds L g z) :
    val (prod L x y) g z=val x g z*val y g z := by
  have hL : (L.n:K)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt L.pos)
  simp only [val,prod,Packing.read,Int.cast_natCast,Nat.cast_mul]
  field_simp [den_nz (K:=K) x,den_nz (K:=K) y,hL]
  unfold holds at h
  linear_combination -(Packing.read g x.b*Packing.read g y.b)*h

def check (P : ZP) (bits slots : ℕ) (x y : Form) : Bool:=
  let w:=minus x y
  decodedCheck (2^bits) slots w.a P && decodedCheck (2^bits) slots w.b P

theorem reflect_eq (P : ZP) (x y : Form) {bits slots : ℕ} (g z : K) (h : eval P g=0)
    (ok : check P bits slots x y=true) : val x g z=val y g z := by
  obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp ok
  have v : val (minus x y) g z=0 := by
    unfold val
    rw [read_eq_zero_of_decoded g h ha,read_eq_zero_of_decoded g h hb]
    simp
  exact sub_eq_zero.mp ((minus_val _ _ _ _).symm.trans v)

end RKResearch.Certified.QuadraticPackedRead
