module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Small division-free elimination for two bilinear clock incidences and
two cubic sections. A moving pair can become the zero vector.  A genuine
finite common root forces the determinant to vanish over any commutative
ring, including degree drops and singular transfer matrices. -/
namespace RKResearch.Certified.SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

structure Pair (R : Type*) where
  x : R
  z : R

def Pair.fits (p : Pair R) (x : R) : Prop := p.x=p.z*x

structure Bi (R : Type*) where
  zz : R
  xz : R
  zx : R
  xx : R

def Bi.eval (F : Bi R) (p q : Pair R) : R :=
  F.zz*p.z*q.z+F.xz*p.x*q.z+F.zx*p.z*q.x+F.xx*p.x*q.x
def Bi.move (F : Bi R) (p : Pair R) : Pair R :=
  ⟨-(F.xz*p.x+F.zz*p.z),F.xx*p.x+F.zx*p.z⟩
def Bi.flip (F : Bi R) : Bi R := ⟨F.zz,F.zx,F.xz,F.xx⟩

theorem Bi.flip_eval (F : Bi R) (x y : R) :
    F.flip.eval ⟨y,1⟩ ⟨x,1⟩=F.eval ⟨x,1⟩ ⟨y,1⟩ := by unfold Bi.eval Bi.flip;ring

theorem Bi.move_fits (F : Bi R) {x y : R} (h : F.eval ⟨x,1⟩ ⟨y,1⟩=0)
    {p : Pair R} (hp : p.fits x) : (F.move p).fits y := by
  unfold Bi.eval at h
  change p.x=p.z*x at hp
  change -(F.xz*p.x+F.zz*p.z)=(F.xx*p.x+F.zx*p.z)*y
  rw [hp]
  linear_combination -p.z*h

structure Cubic (R : Type*) where
  a : R
  b : R
  c : R
  d : R

def Cubic.eval (f : Cubic R) (x : R) := f.a+f.b*x+f.c*x^2+f.d*x^3

structure SymmetricThree (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

def SymmetricThree.det (s : SymmetricThree R) :=
  s.a*(s.d*s.f-s.e^2)-s.b*(s.b*s.f-s.c*s.e)+s.c*(s.b*s.e-s.c*s.d)

def bezout (f g : Cubic R) : SymmetricThree R :=
  ⟨f.b*g.a-g.b*f.a,f.c*g.a-g.c*f.a,f.d*g.a-g.d*f.a,
    f.d*g.a-g.d*f.a+f.c*g.b-g.c*f.b,f.d*g.b-g.d*f.b,f.d*g.c-g.d*f.c⟩

theorem SymmetricThree.det_eq_zero (s : SymmetricThree R) (x : R)
    (h₀ : s.a+s.b*x+s.c*x^2=0) (h₁ : s.b+s.d*x+s.e*x^2=0) (h₂ : s.c+s.e*x+s.f*x^2=0) :
    s.det=0 := by
  unfold det
  linear_combination (s.d*s.f-s.e^2)*h₀-(s.b*s.f-s.c*s.e)*h₁+(s.b*s.e-s.c*s.d)*h₂

/-- Origin is permitted, no nonzero leading coefficient is required, and
the two formal cubics may be identically zero. -/
theorem bezout_det_of_common_root (f g : Cubic R) (x : R) (hf : f.eval x=0) (hg : g.eval x=0) :
    (bezout f g).det=0 := by
  apply SymmetricThree.det_eq_zero _ x
  · unfold bezout
    unfold Cubic.eval at hf hg
    linear_combination (f.b+x*f.c+x^2*f.d)*hg-(g.b+x*g.c+x^2*g.d)*hf
  · unfold bezout
    unfold Cubic.eval at hf hg
    linear_combination (f.c+x*f.d)*hg-(g.c+x*g.d)*hf
  · unfold bezout
    unfold Cubic.eval at hf hg
    linear_combination f.d*hg-g.d*hf

end RKResearch.Certified.SmallProjectiveCubicCut
