module

public import RKCert.ReviewedNative.SDIRK8DelayedPhaseRead
public import RKCert.ReviewedNative.BivariateClockRestriction
public import RKCert.ReviewedNative.SDIRK8QuarticLegendrePure

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bilateral

structure Model where
  n : ℤ
  a : ZP
  b : ZP

def atQ {K : Type*} [CommRing K] (m : Model) (g x : K) : K:=m.n*x^2+eval m.a g*x+eval m.b g
def m7 : Model:=⟨product7D,sub [-product7D] (scale 2 shift7N),sub (scale 2 shift7N) product7N⟩
def m28 : Model:=⟨clock28D,scale (-1) clock28N,[]⟩

section General
variable {K : Type*} [CommRing K]

def cubic (g x : K) : K := (x-g)^3-6*g*(x-g)^2+3*g^2*(x-g)+4*g^3

def scalarNorm (n a b c d : K) : K:=n*c^2-a*c*d+b*d^2
def c0 (g n a b : K) : K:=a*b+9*g*n*b-6*g^3*n^2
def c1 (g n a b : K) : K:=a^2-n*b+9*g*n*a+18*g^2*n^2

theorem zero_norm (n a b c d x : K) (h : n*x^2+a*x+b=0) (v : c+d*x=0) :
    scalarNorm n a b c d=0 := by
  unfold scalarNorm
  linear_combination d^2*h+(n*c-n*d*x-a*d)*v

theorem cubic_zero_norm (g n a b x : K) (h : n*x^2+a*x+b=0) (v : cubic g x=0) :
    scalarNorm n a b (c0 g n a b) (c1 g n a b)=0 := by
  apply zero_norm n a b _ _ x h
  unfold c0 c1
  unfold cubic at v
  linear_combination n^2*v+(a-n*x+9*g*n)*h

end General

variable {K : Type*} [Field K] [CharZero K]

theorem seven_roots {g x y : K} (a : Seven g x y) : atQ m7 g x=0 ∧ atQ m7 g (1-y)=0 := by
  have h:=(eq_div_iff (Int.cast_ne_zero.mpr (by decide : shift7D≠0))).mp a.1
  have v:=(eq_div_iff (Int.cast_ne_zero.mpr (by decide : product7D≠0))).mp a.2
  simp only [atQ,m7,eval_sub,eval_scale,eval,Int.cast_neg,mul_zero,add_zero]
  have eq : (product7D:K)=2*(shift7D:K):=by exact_mod_cast (by decide : product7D=2*shift7D)
  rw [eq] at v ⊢
  push_cast
  constructor
  · linear_combination (2*x-2)*h+v
  · linear_combination -2*y*h+v

theorem twenty_eight_roots {g x y : K} (a : TwentyEight g x y) :
    atQ m28 g x=0 ∧ atQ m28 g (1-y)=0 := by
  have h:=(eq_div_iff (Int.cast_ne_zero.mpr (by decide : clock28D≠0))).mp a.1
  have z : 1-y=x:=by linear_combination -a.2
  rw [z]
  simp only [atQ,m28,eval_scale,eval,Int.cast_neg,Int.cast_one,neg_one_mul,add_zero,and_self]
  linear_combination x*h

end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
