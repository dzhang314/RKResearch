module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.OneAxis
open Lean.Grind
variable {R : Type} [CommRing R]

theorem terminalSquare (D s w p l x j : R)
  (h : s*w = -D) (q : w^2 = l*(1-x)*j+w*p) :
    D^2+D*s*p-l*s^2*(1-x)*j = 0 := by
  have hd : D = -(s*w) := by grind only
  calc
    D^2+D*s*p-l*s^2*(1-x)*j = (-(s*w))^2+(-(s*w))*s*p-l*s^2*(1-x)*j := by
      rw [hd]
    _ = s^2*(w^2-l*(1-x)*j-w*p) := by
      clear hd h q
      grind only
    _ = 0 := by rw [q]; grind only

theorem doubleRoot (x t d s p : R) :
    (x-t)*((x-t)*d)+((x-t)*s)*((x-t)*p)=(x-t)^2*(d+s*p) := by
  grind only
end RKResearch.DIRK14.M4.OneAxis
#print axioms RKResearch.DIRK14.M4.OneAxis.terminalSquare
#print axioms RKResearch.DIRK14.M4.OneAxis.doubleRoot
