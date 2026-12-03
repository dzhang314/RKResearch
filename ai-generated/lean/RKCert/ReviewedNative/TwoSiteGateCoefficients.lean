module

public import RKCert.ReviewedNative.TwoSiteQuadraticMomentGate
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.TwoSiteSquare
variable {K : Type*} [CommRing K]

structure Pencil (K : Type*) where
  w : K
  a : K
  b : K
  m : K
  u : K
  n : K
  v : K
  d : K
  s : K
  e : K
  t : K

def Pencil.read (p : Pencil K) (r : K) : K:=
  p.w*(p.m+r*p.u)*(p.n+r*p.v)+p.a*(p.d+r*p.s)*(p.n+r*p.v)+p.b*(p.e+r*p.t)*(p.m+r*p.u)
def Pencil.c0 (p : Pencil K) : K:=p.w*p.m*p.n+p.a*p.d*p.n+p.b*p.e*p.m
def Pencil.c1 (p : Pencil K) : K:=
  p.w*(p.u*p.n+p.m*p.v)+p.a*(p.s*p.n+p.d*p.v)+p.b*(p.t*p.m+p.e*p.u)
def Pencil.c2 (p : Pencil K) : K:=p.w*p.u*p.v+p.a*p.s*p.v+p.b*p.t*p.u

theorem Pencil.expand (p : Pencil K) (r : K) : p.read r=p.c0+r*p.c1+r^2*p.c2 := by
  unfold Pencil.read Pencil.c0 Pencil.c1 Pencil.c2
  ring

def pencil (T : Jet K) (g x y : K) : Pencil K:=
  let L:=x-y
  let a:=T.y1-y*T.y0
  let b:=x*T.y0-T.y1
  ⟨L^2*squareRead T g+4*L*(kappa g x*a+kappa g y*b),4*a^2,4*b^2,
   markRead T g 0 y,T.m 2-y*T.m 1,markRead T g 0 x,T.m 2-x*T.m 1,
   contact g 0 y x,x*(x-y),contact g 0 x y,y*(y-x)⟩

theorem pencil_read (T : Jet K) (g x y r : K) : gate T g r x y=(pencil T g x y).read r := by
  have m (j : K) : markRead T g r j=markRead T g 0 j+r*(T.m 2-j*T.m 1) :=by unfold markRead;ring
  have c (i j : K) : contact g r j i=contact g 0 j i+r*(i*(i-j)) :=by unfold contact donor;ring
  unfold gate
  rw [m y,m x,c x y,c y x]
  rfl

structure Fit {K : Type*} [CommRing K] (p : Pencil K) (r : K) : Prop where
  constant_zero : p.c0=0
  leading_ne : p.c2≠0
  root : p.c1+r*p.c2=0
  distinct : r≠0

theorem root_options {K : Type*} [Field K] {T : Jet K} {g x y t r : K} (fit : Fit (pencil T g x y) r)
    (zero : gate T g t x y=0) : t=0 ∨ t=r := by
  rw [pencil_read,Pencil.expand,fit.constant_zero,zero_add] at zero
  have q : t*(t-r)*(pencil T g x y).c2=0:=by linear_combination zero-t*fit.root
  exact (mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_right fit.leading_ne)).imp_right sub_eq_zero.mp

end RKResearch.Certified.TwoSiteSquare
