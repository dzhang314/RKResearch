module

public import RKCert.ReviewedNative.GradedIntegralCutCoordinates

@[expose] public section
/-! An affine three-input identity follows from the eight homogeneous
basis coefficients. The three clock values are independent field or
ring elements; they need not belong to the parameter's ground field. -/
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

def mix (x a b : R) := a+x*b
def mpair (x : R) (p q : Pair R) : Pair R := ⟨mix x p.x q.x,mix x p.z q.z⟩

def cubeRead (F : Bool→Bool→Bool→R) (x y z : R) :=
  mix z (mix y (mix x (F false false false) (F true false false))
      (mix x (F false true false) (F true true false)))
    (mix y (mix x (F false false true) (F true false true))
      (mix x (F false true true) (F true true true)))

theorem l1 (u : Tri R) (a : R) (s t v w : Pair R) :
    u.eval (mpair a s t) v w=mix a (u.eval s v w) (u.eval t v w) := by
  unfold Tri.eval Bi.eval mpair mix
  ring

theorem l2 (u : Tri R) (a : R) (v s t w : Pair R) :
    u.eval v (mpair a s t) w=mix a (u.eval v s w) (u.eval v t w) := by
  unfold Tri.eval Bi.eval mpair mix
  ring

theorem l3 (u : Tri R) (a : R) (v w s t : Pair R) :
    u.eval v w (mpair a s t)=mix a (u.eval v w s) (u.eval v w t) := by
  unfold Tri.eval mpair mix
  ring

theorem interpolate (u : Tri R) (a b c : Bool→Pair R) (x y z : R) :
    u.eval (mpair x (a false) (a true)) (mpair y (b false) (b true)) (mpair z (c false) (c true)) =
      cubeRead (fun i j k => u.eval (a i) (b j) (c k)) x y z := by
  simp only [cubeRead,l3,l2,l1]

theorem scaleRead (M : R) (F : Bool→Bool→Bool→R) (x y z : R) :
    M*cubeRead F x y z=cubeRead (fun i j k=>M*F i j k) x y z := by
  unfold cubeRead mix
  ring

theorem productRead (M : R) (a b c : Bool→R) (x y z : R) :
    cubeRead (fun i j k=>M*a i*b j*c k) x y z=
    M*mix x (a false) (a true)*mix y (b false) (b true)*mix z (c false) (c true) := by
  unfold cubeRead mix
  ring

theorem linear_factors (u : Tri R) (a b c : Bool→Pair R) (h j k : Bool→R)
    (mass pivot x y z : R)
    (test : ∀ i1 i2 i3,mass*u.eval (a i1) (b i2) (c i3)=pivot*h i1*j i2*k i3) :
    mass*u.eval (mpair x (a false) (a true)) (mpair y (b false) (b true))
       (mpair z (c false) (c true))=
       pivot*mix x (h false) (h true)*mix y (j false) (j true)*mix z (k false) (k true) := by
  rw [interpolate,scaleRead]
  have e : (fun i l r=>mass*u.eval (a i) (b l) (c r))=(fun i l r=>pivot*h i*j l*k r) := by
    funext i l r;exact test i l r
  rw [e,productRead]

def scaled (v : R) (s : Pair R) : Pair R := ⟨v*s.x,v*s.z⟩

theorem original_zero {u : Tri R} {p q r : Pair R} (v w t : R) (h : u.eval p q r=0) :
    u.eval (scaled v p) (scaled w q) (scaled t r)=0 := by
  calc
    _=v*w*t*u.eval p q r := by unfold Tri.eval Bi.eval scaled;ring
    _=0 := by rw [h,mul_zero]

end RKResearch.Certified.Graded.IntegralWord.LocalRead
