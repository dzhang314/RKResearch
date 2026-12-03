module

public import RKCert.ReviewedNative.SDIRK8BilateralTensorRows
public import RKCert.ReviewedNative.IntegerPackedQuotientDecode

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Bilateral
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

structure Section3 (R : Type*) where
  a : R
  b : R
  c : R

def combine (h p q r : ZP) : Expr :=
  .plus (.plus (.coeff 36 (.atom p)) (.coeff 6 (.times (.atom h) (.atom q))))
    (.times (.times (.atom h) (.atom h)) (.atom r))

def fixFirst (h : ZP) (q : Grid ZP) : Section3 Expr:=
  ⟨combine h q.c00 q.c10 q.c20,combine h q.c01 q.c11 q.c21,
   .plus (.coeff 36 (.atom q.c02)) (.coeff 6 (.times (.atom h) (.atom q.c12)))⟩

def fixSecond (h : ZP) (q : Grid ZP) : Section3 Expr:=
  ⟨combine h q.c00 q.c01 q.c02,combine h q.c10 q.c11 q.c12,
   .plus (.coeff 36 (.atom q.c20)) (.coeff 6 (.times (.atom h) (.atom q.c21)))⟩

def cross (a b : Section3 Expr) : Expr:=.minus (.times a.a b.b) (.times b.a a.b)

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem grid_fixed_first (h : ZP) (q : Grid ZP) (g x y : K) (fit : 6*x=eval h g) :
    36*q.value g x y=read g (fixFirst h q).a+y*read g (fixFirst h q).b+y^2*read g (fixFirst h q).c := by
  simp only [fixFirst,combine,Packing.read,Grid.value]
  rw [←fit]
  push_cast
  ring

omit [CharZero K] in
theorem grid_fixed_second (h : ZP) (q : Grid ZP) (g x y : K) (fit : 6*y=eval h g) :
    36*q.value g x y=read g (fixSecond h q).a+x*read g (fixSecond h q).b+x^2*read g (fixSecond h q).c := by
  simp only [fixSecond,combine,Packing.read,Grid.value]
  rw [←fit]
  push_cast
  ring

omit [CharZero K] in
theorem cross_zero (a b : Section3 Expr) (g x : K) (a2 : read g a.c=0) (b2 : read g b.c=0)
    (left : read g a.a+x*read g a.b+x^2*read g a.c=0)
    (right : read g b.a+x*read g b.b+x^2*read g b.c=0) : read g (cross a b)=0 := by
  rw [a2,mul_zero,add_zero] at left
  rw [b2,mul_zero,add_zero] at right
  change read g a.a*read g b.b-read g b.a*read g a.b=0
  linear_combination (read g b.b)*left-(read g a.b)*right

def unitExpr (p : Expr) (w : ZP) (n : ℤ) : Expr :=
  .minus (.times p (.atom w)) (.atom [n])

theorem certified_nonzero (p : Expr) (w P : ZP) (n : ℤ) (g : K) (hn : n≠0)
    (root : eval P g=0) {B slots : ℕ}
    (chk : decodedCheck B slots (unitExpr p w n) P=true) : read g p≠0 := by
  have e:=read_eq_zero_of_decoded g root chk
  change read g p*eval w g-((n:K)+g*0)=0 at e
  intro bad
  apply (Int.cast_ne_zero.mpr hn : (n:K)≠0)
  simpa [bad] using e

end RKResearch.Certified.Graded.IntegralWord.Bilateral
