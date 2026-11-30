module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.FirstFive
open Lean.Grind
variable {R : Type} [CommRing R]

def V (u v z x : R) := x^3-u*x^2+v*x-z
def F (u v z x : R) := 12*x^5-15*u*x^4+20*v*x^3-30*z*x^2
def H (u v z x : R) := 10*x^6-12*u*x^5+15*v*x^4-20*z*x^3

theorem cleared_difference (u v z l m k t x : R) :
    H u v z x-(l*x+m)*F u v z x-60*k*x^2*(x-t)*V u v z x =
      (10-12*l-60*k)*x^6
      + ((-12+15*l+60*k)*u-12*m+60*k*t)*x^5
      + ((15-20*l-60*k)*v+15*m*u-60*k*t*u)*x^4
      + ((-20+30*l+60*k)*z-20*m*v+60*k*t*v)*x^3
      + (30*m-60*k*t)*z*x^2 := by
  unfold H F V
  grind only

theorem slope_relations (l k m u v z t : R)
    (g : 60*k = 10-12*l) (m0 : m = 2*k*t)
    (hu : (-12+15*l+60*k)*u-12*m+60*k*t=0)
    (hv : (15-20*l-60*k)*v+15*m*u-60*k*t*u=0)
    (hz : (-20+30*l+60*k)*z-20*m*v+60*k*t*v=0) :
    (3*l-2)*u+36*k*t=0 ∧ (5-8*l)*v-30*k*t*u=0 ∧
      (18*l-10)*z+20*k*t*v=0 := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      (3*l-2)*u+36*k*t =
          (-12+15*l+(10-12*l))*u-12*(2*k*t)+60*k*t := by
            clear g m0 hu hv hz
            grind only
      _ = (-12+15*l+60*k)*u-12*m+60*k*t := by rw [g,m0]
      _ = 0 := hu
  · calc
      (5-8*l)*v-30*k*t*u =
          (15-20*l-(10-12*l))*v+15*(2*k*t)*u-60*k*t*u := by
            clear g m0 hu hv hz
            grind only
      _ = (15-20*l-60*k)*v+15*m*u-60*k*t*u := by rw [g,m0]
      _ = 0 := hv
  · calc
      (18*l-10)*z+20*k*t*v =
          (-20+30*l+(10-12*l))*z-20*(2*k*t)*v+60*k*t*v := by
            clear g m0 hu hv hz
            grind only
      _ = (-20+30*l+60*k)*z-20*m*v+60*k*t*v := by rw [g,m0]
      _ = 0 := hz

theorem scaled_remainder (u v z d p x : R) :
    (x+d)*(x-1)*V u v z x+p*(12*x^4-15*u*x^3+20*v*x^2-30*z*x) =
      x^5+(d-(u+1)+12*p)*x^4+
      (v+u-d*(u+1)-15*p*u)*x^3+
      (-(z+v)+d*(v+u)+20*p*v)*x^2+
      (z-d*(z+v)-30*p*z)*x+d*z := by
  unfold V
  grind only
end RKResearch.DIRK14.M4.FirstFive
#print axioms RKResearch.DIRK14.M4.FirstFive.cleared_difference
#print axioms RKResearch.DIRK14.M4.FirstFive.slope_relations
#print axioms RKResearch.DIRK14.M4.FirstFive.scaled_remainder
