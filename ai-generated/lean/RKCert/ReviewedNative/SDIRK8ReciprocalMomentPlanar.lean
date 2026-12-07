module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentKernel
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two planar determinants in the initial Segre equations. No
transverse coordinate is divided in the factorization. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [CommRing R]

def planeDet (p q : Vec3 R) : R := p.u*q.v-p.v*q.u
def transverse (p : Vec3 R) : R := p.w-2*p.v

theorem planar_segre (a b c d : Vec3 R)
    (hb : b.w=2*b.v) (hd : d.w=2*d.v) :
    segre (cofactors ⟨a,b,c,d⟩)=
      planeDet b d*
        planeDet
          (Vec3.add (Vec3.scale (transverse c) a) (Vec3.scale (-transverse a) c))
          (Vec3.add (Vec3.scale (transverse c) b) (Vec3.scale (-transverse a) d)) := by
  unfold segre cofactors det3 planeDet transverse Vec3.add Vec3.scale
  rw [hb,hd]
  ring

theorem segre_left_scale (a : R) (C : FourCols R) :
    segre (cofactors ⟨Vec3.scale a C.c0,C.c1,Vec3.scale a C.c2,C.c3⟩)=
      a^3*segre (cofactors C) := by
  unfold segre cofactors det3 Vec3.scale
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
