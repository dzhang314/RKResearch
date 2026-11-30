module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.ActiveSeventh
open Lean.Grind
variable {R : Type} [CommRing R]

theorem scalar_cross (d s w j a : R)
    (h : d=s*w) (g : j=a*w) :
    a*d-s*j=0 := by
  rw [h,g]
  grind only

theorem difference (constant old new p : R)
    (h : constant=old*p) (g : constant=new*p) :
    (old-new)*p=0 := by
  calc
    _ = old*p-new*p := by grind only
    _ = 0 := by rw [←h,←g]; grind only

theorem shifted_sixth (a q k x h v : R)
    (g : a*v=a*q+k*x*h) :
    a*(v-q)=k*x*h := by
  calc
    _ = a*v-a*q := by grind only
    _ = _ := by rw [g]; grind only
end RKResearch.DIRK14.M4.ActiveSeventh
#print axioms RKResearch.DIRK14.M4.ActiveSeventh.scalar_cross
#print axioms RKResearch.DIRK14.M4.ActiveSeventh.difference
#print axioms RKResearch.DIRK14.M4.ActiveSeventh.shifted_sixth

end
