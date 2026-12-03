module

public import RKCert.ReviewedNative.SmallProjectiveCubicCut

@[expose] public section
namespace RKResearch.Certified.SmallProjectiveCubicCut.Segre
variable {R : Type*} [CommRing R]

structure Col (R : Type*) where
  a : R
  b : R
  c : R

def det (x y z : Col R) : R:=x.a*(y.b*z.c-y.c*z.b)-y.a*(x.b*z.c-x.c*z.b)+z.a*(x.b*y.c-x.c*y.b)
def get {S : Type*} (m : Bi S→S) (u v w : Bi S) : Col S:=⟨m u,m v,m w⟩
def minor0 (u v w : Bi R) := det (get Bi.xz u v w) (get Bi.zx u v w) (get Bi.zz u v w)
def minor1 (u v w : Bi R) := -det (get Bi.xx u v w) (get Bi.zx u v w) (get Bi.zz u v w)
def minor2 (u v w : Bi R) := det (get Bi.xx u v w) (get Bi.xz u v w) (get Bi.zz u v w)
def minor3 (u v w : Bi R) := -det (get Bi.xx u v w) (get Bi.xz u v w) (get Bi.zx u v w)
def gate (u v w : Bi R) := minor0 u v w*minor3 u v w-minor1 u v w*minor2 u v w

/-- The minors at a finite common clock pair are a single scalar
multiple of `(xy,x,y,1)`. The scalar may be zero; no matrix inverse
or projective rank premise is used. -/
theorem affine_minors (u v w : Bi R) (x y : R) (a : u.eval ⟨x,1⟩ ⟨y,1⟩=0)
    (b : v.eval ⟨x,1⟩ ⟨y,1⟩=0) (c : w.eval ⟨x,1⟩ ⟨y,1⟩=0) :
    minor0 u v w=x*y*minor3 u v w ∧ minor1 u v w=x*minor3 u v w ∧ minor2 u v w=y*minor3 u v w := by
  have cv (p : Bi R) (eq : p.eval ⟨x,1⟩ ⟨y,1⟩=0) : p.zz= -(p.xz*x+p.zx*y+p.xx*(x*y)):=by
    unfold Bi.eval at eq
    linear_combination eq
  simp only [minor0,minor1,minor2,minor3,det,get,cv u a,cv v b,cv w c]
  constructor
  · ring
  constructor <;> ring

theorem gate_zero (u v w : Bi R) (x y : R) (a : u.eval ⟨x,1⟩ ⟨y,1⟩=0)
    (b : v.eval ⟨x,1⟩ ⟨y,1⟩=0) (c : w.eval ⟨x,1⟩ ⟨y,1⟩=0) : gate u v w=0 := by
  obtain ⟨h0,h1,h2⟩:=affine_minors u v w x y a b c
  rw [gate,h0,h1,h2]
  ring

end RKResearch.Certified.SmallProjectiveCubicCut.Segre
