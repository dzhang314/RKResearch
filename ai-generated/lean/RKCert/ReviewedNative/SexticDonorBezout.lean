module

public import RKCert.ReviewedNative.GradedPolynomialMomentWindow
import Mathlib.Tactic.Ring

@[expose] public section
/-! A degree-six Bézout identity, with neither a division nor a choice
of a root. Its hypotheses are the twelve individual coefficient equations. -/
namespace RKResearch.Certified.SexticDonorBezout
open MomentWindow
variable {K : Type*} [CommRing K]

def sextic (a : ℕ→K) (t : K) := eval t [a 0,a 1,a 2,a 3,a 4,a 5,a 6]
def quintic (a : ℕ→K) (t : K) := eval t [a 0,a 1,a 2,a 3,a 4,a 5]

def c0 (a b l r : ℕ→K) := a 0*l 0+b 0*r 0

def c1 (a b l r : ℕ→K) := a 1*l 0+a 0*l 1+b 1*r 0+b 0*r 1

def c2 (a b l r : ℕ→K) := a 2*l 0+a 1*l 1+a 0*l 2+b 2*r 0+b 1*r 1+b 0*r 2

def c3 (a b l r : ℕ→K) := a 3*l 0+a 2*l 1+a 1*l 2+a 0*l 3+b 3*r 0+b 2*r 1+b 1*r 2+b 0*r 3

def c4 (a b l r : ℕ→K) := a 4*l 0+a 3*l 1+a 2*l 2+a 1*l 3+a 0*l 4+b 4*r 0+b 3*r 1+b 2*r 2+b 1*r 3+b 0*r 4

def c5 (a b l r : ℕ→K) := a 5*l 0+a 4*l 1+a 3*l 2+a 2*l 3+a 1*l 4+a 0*l 5+b 5*r 0+b 4*r 1+b 3*r 2+b 2*r 3+b 1*r 4+b 0*r 5

def c6 (a b l r : ℕ→K) := a 6*l 0+a 5*l 1+a 4*l 2+a 3*l 3+a 2*l 4+a 1*l 5+b 6*r 0+b 5*r 1+b 4*r 2+b 3*r 3+b 2*r 4+b 1*r 5

def c7 (a b l r : ℕ→K) := a 6*l 1+a 5*l 2+a 4*l 3+a 3*l 4+a 2*l 5+b 6*r 1+b 5*r 2+b 4*r 3+b 3*r 4+b 2*r 5

def c8 (a b l r : ℕ→K) := a 6*l 2+a 5*l 3+a 4*l 4+a 3*l 5+b 6*r 2+b 5*r 3+b 4*r 4+b 3*r 5

def c9 (a b l r : ℕ→K) := a 6*l 3+a 5*l 4+a 4*l 5+b 6*r 3+b 5*r 4+b 4*r 5

def c10 (a b l r : ℕ→K) := a 6*l 4+a 5*l 5+b 6*r 4+b 5*r 5

def c11 (a b l r : ℕ→K) := a 6*l 5+b 6*r 5

structure Certificate (a b l r : ℕ→K) : Prop where
  e0 : c0 a b l r=1
  e1 : c1 a b l r=0
  e2 : c2 a b l r=0
  e3 : c3 a b l r=0
  e4 : c4 a b l r=0
  e5 : c5 a b l r=0
  e6 : c6 a b l r=0
  e7 : c7 a b l r=0
  e8 : c8 a b l r=0
  e9 : c9 a b l r=0
  e10 : c10 a b l r=0
  e11 : c11 a b l r=0

set_option maxHeartbeats 1600000 in
theorem identity (a b l r : ℕ→K) (h : Certificate a b l r) (t : K) :
    sextic a t*quintic l t+sextic b t*quintic r t=1 := by
  calc
    _ = eval t [c0 a b l r,c1 a b l r,c2 a b l r,c3 a b l r,c4 a b l r,c5 a b l r,c6 a b l r,c7 a b l r,c8 a b l r,c9 a b l r,c10 a b l r,c11 a b l r] := by
      simp only [sextic,quintic,eval,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11]
      ring
    _ = 1 := by simp only [h.e0,h.e1,h.e2,h.e3,h.e4,h.e5,h.e6,h.e7,h.e8,h.e9,h.e10,h.e11,eval,mul_zero,add_zero]

theorem no_common [Nontrivial K] (a b l r : ℕ→K) (h : Certificate a b l r) (t : K)
    (ha : sextic a t=0) (hb : sextic b t=0) : False := by
  have e:=identity a b l r h t
  rw [ha,hb,zero_mul,zero_mul,add_zero] at e
  exact zero_ne_one e

end RKResearch.Certified.SexticDonorBezout
