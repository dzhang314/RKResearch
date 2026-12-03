module

public import RKCert.ReviewedNative.GradedThreeCoordinateKernel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.AffineCubicSecants
open ThreeCoordinateKernel
variable {K : Type*} [Field K]

def value3 (h a b c x : K) := h+a*x+b*x^2+c*x^3

structure Secant (h a b c s p : K) : Prop where
  ss : c*s^2=c*p-b*s-a
  sp : c*s*p=h-b*p
  pp : c*p^2=h*s+a*p

theorem distinct_secant {h a b c x y : K} (n : x≠y) (hx : value3 h a b c x=0)
    (hy : value3 h a b c y=0) : Secant h a b c (x+y) (x*y) := by
  unfold value3 at hx hy
  have cut {z w : K} (e : (x-y)*(z-w)=0) : z=w :=
    sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr n))
  constructor
  · apply cut
    linear_combination hx-hy
  · apply cut
    linear_combination y*hx-x*hy
  · apply cut
    linear_combination y^2*hx-x^2*hy

def aff (r : Triple K) (s p : K) := r.a+r.b*s+r.c*p

def pushS (h a b c : K) (r : Triple K) : Triple K :=
  ⟨0-a*r.b+h*r.c,c*r.a-b*r.b,c*r.b-b*r.c⟩
def pushP (h a b c : K) (r : Triple K) : Triple K :=
  ⟨h*r.b,h*r.c,c*r.a-b*r.b+a*r.c⟩
def pushX (h a b c : K) (r : Triple K) : Triple K :=
  ⟨0-h*r.c,c*r.a-a*r.c,c*r.b-b*r.c⟩

theorem push_sum (h a b c s p : K) (e : Secant h a b c s p) (r : Triple K) :
    aff (pushS h a b c r) s p=c*s*aff r s p := by
  dsimp only [aff,pushS]
  linear_combination (-r.b)*e.ss-r.c*e.sp

theorem push_product (h a b c s p : K) (e : Secant h a b c s p) (r : Triple K) :
    aff (pushP h a b c r) s p=c*p*aff r s p := by
  dsimp only [aff,pushP]
  linear_combination (-r.b)*e.sp-r.c*e.pp

theorem push_root (h a b c x : K) (hx : value3 h a b c x=0) (r : Triple K) :
    aff (pushX h a b c r) x (x*x)=c*x*aff r x (x*x) := by
  dsimp only [aff,pushX]
  unfold value3 at hx
  linear_combination (-r.c)*hx

def minor (r t v : Triple K) :=
  r.a*(t.b*v.c-t.c*v.b)-r.b*(t.a*v.c-t.c*v.a)+r.c*(t.a*v.b-t.b*v.a)

/-- The common affine evaluation has leading coordinate one, even if
all row minors vanish. Neither a clock nor a row pivot is inverted. -/
theorem minor_zero {r t v : Triple K} {s p : K} (h : aff r s p=0) (k : aff t s p=0)
    (l : aff v s p=0) : minor r t v=0 := by
  unfold aff at h k l
  unfold minor
  linear_combination (t.b*v.c-t.c*v.b)*h+(r.c*v.b-r.b*v.c)*k+(r.b*t.c-r.c*t.b)*l

theorem divide_row {r t : Triple K} {s p d : K} (h : aff r s p=0) (nd : d≠0)
    (a : r.a=d*t.a) (b : r.b=d*t.b) (c : r.c=d*t.c) : aff t s p=0 := by
  unfold aff at h ⊢
  rw [a,b,c] at h
  have e : d*(t.a+t.b*s+t.c*p)=0:=by linear_combination h
  exact (mul_eq_zero.mp e).resolve_left nd

end RKResearch.Certified.AffineCubicSecants
