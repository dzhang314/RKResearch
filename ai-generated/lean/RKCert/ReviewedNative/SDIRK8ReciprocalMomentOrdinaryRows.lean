module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentNaturality
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfResidueObstruction
import Mathlib.Tactic.Ring

@[expose] public section

/-! Literal scalar ordinary-row recipe, with q=1 and y=x−a.
The formulas are the same small archive brackets; the field adapter
will compare directly with those definitions, not an expanded row. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S : Type*} [CommRing R] [CommRing S]

def momentBeta (v : R) := 1+2*v-v^2
def momentFeed (v : R) := 4*v-momentBeta v*(2-v)
def momentS0 (v : R) := 2*(3*v-2)*(1+v)-2*momentFeed v
def momentS1 (v : R) := -2*(3*v-2)*(2+v)+4*momentFeed v
def momentS2 (v : R) := 2*(3*v-2)-momentFeed v

def momentRearD (v q y : R) :=
  (-6*momentFeed v-3*momentBeta v*momentS1 v-2*momentS2 v*(momentBeta v-1))*q+
  (6*momentFeed v-2*momentS2 v*(momentBeta v+1))*y

def momentRearP (v q y : R) :=
  (-6*momentBeta v*momentS0 v)*q^3+
  (6*momentBeta v*(momentS0 v-momentS1 v))*q^2*y+
  (3*momentBeta v*momentS1 v-6*momentBeta v*momentS2 v)*q*y^2+
  2*momentBeta v*momentS2 v*y^3

def momentRearT (v q y : R) :=
  momentS0 v*q^2+momentS1 v*q*y+momentS2 v*y^2

def momentBE (v q y e f : R) :=
  6*momentBeta v*momentFeed v*q*f-momentRearD v q y*e

def momentZE (v q y e f : R) :=
  6*momentBeta v*q*momentRearT v q y*f-momentRearP v q y*e

def ordinaryMomentRow (x u v a E O : R) : Vec3 R :=
  ⟨ordinaryForwardPoly u a*momentBE v 1 (x-a) E O,
   (2+4*u)*momentZE v 1 (x-a) E O,
   (2+4*u)*(x-a)*momentZE v 1 (x-a) E O⟩

theorem ordinaryMomentRow_map (f : R→+*S) (x u v a E O : R) :
    (ordinaryMomentRow x u v a E O).map f=
      ordinaryMomentRow (f x) (f u) (f v) (f a) (f E) (f O) := by
  apply Vec3.eq_fields
  all_goals simp [ordinaryMomentRow,Vec3.map,ordinaryForwardPoly,momentBE,momentZE,
    momentRearD,momentRearP,momentRearT,momentBeta,momentFeed,momentS0,momentS1,momentS2,map_ofNat]

theorem ordinaryMomentRow_scale (x u v a k E O : R) :
    ordinaryMomentRow x u v a (k*E) (k*O)=Vec3.scale k (ordinaryMomentRow x u v a E O) := by
  apply Vec3.eq_fields
  all_goals simp only [ordinaryMomentRow,momentBE,momentZE,Vec3.scale]
  all_goals ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
