module

public import RKCert.ReviewedNative.GradedFourResidualRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MomentWindow
variable {K : Type*} [CommRing K]

def cross (p q : Triple K) : Triple K:=
  ⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩
def dot (p q : Triple K) : K:=p.x*q.x+p.y*q.y+p.z*q.z

theorem det_zero {p q r : Triple K} {u v : K}
    (h : p.atPair u v=0) (j : q.atPair u v=0) (k : r.atPair u v=0) : dot (cross p q) r=0 := by
  unfold Triple.atPair at h j k
  unfold dot cross
  dsimp only
  linear_combination (q.x*r.y-q.y*r.x)*h+(r.x*p.y-r.y*p.x)*j+(p.x*q.y-p.y*q.x)*k

structure Cubic (K : Type*) where
  a : K
  b : K
  c : K
  d : K
def Cubic.read (C : Cubic K) (t : K) : K:=C.a+t*(C.b+t*(C.c+t*C.d))

def commonCross (C : FourRows K) (k : ℕ) : Triple K:=
  match k with
  | 0=>cross (C.F 0) (C.F 1)
  | 1=>blend 1 (cross (C.F 0) (C.R 1)) (cross (C.R 0) (C.F 1))
  | _=>cross (C.R 0) (C.R 1)

def coeffMinor (C : FourRows K) (j : ℕ) : Cubic K:=
  let u:=commonCross C 0
  let v:=commonCross C 1
  let w:=commonCross C 2
  ⟨dot u (C.F j),dot v (C.F j)+dot u (C.R j),
    dot w (C.F j)+dot v (C.R j),dot w (C.R j)⟩

theorem coeffMinor_read (C : FourRows K) (j : ℕ) (t : K) :
    (coeffMinor C j).read t=dot
      (cross (blend t (C.R 0) (C.F 0)) (blend t (C.R 1) (C.F 1))) (blend t (C.R j) (C.F j)) := by
  simp only [coeffMinor,Cubic.read,commonCross,dot,cross,blend]
  ring

/-- Six original coefficient equalities give a polynomial Bézout
identity for every scalar in the tableau field. Zero leading
coefficients present no exception. -/
structure Bezout (A B : Cubic K) (U V : Triple K) : Prop where
  c0 : A.a*U.x+B.a*V.x=1
  c1 : A.b*U.x+A.a*U.y+B.b*V.x+B.a*V.y=0
  c2 : A.c*U.x+A.b*U.y+A.a*U.z+B.c*V.x+B.b*V.y+B.a*V.z=0
  c3 : A.d*U.x+A.c*U.y+A.b*U.z+B.d*V.x+B.c*V.y+B.b*V.z=0
  c4 : A.d*U.y+A.c*U.z+B.d*V.y+B.c*V.z=0
  c5 : A.d*U.z+B.d*V.z=0

theorem Bezout.evaluate {A B : Cubic K} {U V : Triple K} (q : Bezout A B U V) (t : K) :
    A.read t*(U.x+t*(U.y+t*U.z))+B.read t*(V.x+t*(V.y+t*V.z))=1 := by
  unfold Cubic.read
  linear_combination q.c0+t*q.c1+t^2*q.c2+t^3*q.c3+t^4*q.c4+t^5*q.c5

theorem no_four_rows [Nontrivial K] {C : FourRows K} {U V : Triple K}
    (bez : Bezout (coeffMinor C 2) (coeffMinor C 3) U V) (t u v : K)
    (kill : ∀ k,k<4→(blend t (C.R k) (C.F k)).atPair u v=0) : False := by
  have zero (k : ℕ) (sm : k<4) : (coeffMinor C k).read t=0:=
    (coeffMinor_read C k t).trans (det_zero (kill 0 (by decide)) (kill 1 (by decide)) (kill k sm))
  have v:=bez.evaluate t
  rw [zero 2 (by decide),zero 3 (by decide),zero_mul,zero_mul,add_zero] at v
  exact zero_ne_one v

end RKResearch.Certified.MomentWindow
