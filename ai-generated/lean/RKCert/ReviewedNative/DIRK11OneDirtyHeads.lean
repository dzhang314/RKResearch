module

/-! Cleared scalar bridges in the normalized DIRK11 one-dirty census. -/@[expose] public section
namespace RKResearch.DIRK11OneDirtyHeads
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The dirty clock cancels from the relation of the first two genuine heads. -/
theorem dirty_clock_cancels (p q xi : R) :
    2*(xi-p)*(xi-q)-(p-xi)*(p-2*xi) = (p-xi)*(2*q-p) := by grind

/-- The live grouped Dh read identifies the last physical head even if
the two effective physical weights do not match their ordinary mass. -/
theorem weighted_last (b w agg gx h2 h3 : R) (h : b*h2+(w-b)*h3=0) :
    (w*agg-b*gx)*h3+b*gx*h2 = w*(agg-gx)*h3 := by
  have h' : b*h2+(w-b)*h3=0 := h
  calc
    (w*agg-b*gx)*h3+b*gx*h2 =
      w*(agg-gx)*h3+gx*(b*h2+(w-b)*h3) := by grind
    _ = w*(agg-gx)*h3 := by rw [h']; grind

/-- At a future pure row the split head tap at the fifth numerically
equals its mass-normalized correction, without choosing either weight. -/
theorem grouped_alias_tap (a w b tap h2 h3 : R)
    (h : b*h2+(w-b)*h3=0) (rt : a*w=tap*b) :
    w*(a*(h2-h3)+tap*h3)=0 := by
  have e : b*(h2-h3) = -(w*h3) := by grind
  calc
    w*(a*(h2-h3)+tap*h3) =
      (a*w)*(h2-h3)+w*tap*h3 := by grind
    _ = tap*(b*(h2-h3))+w*tap*h3 := by rw [rt]; grind
    _ = 0 := by rw [e]; grind

/-- The physical repeated fourth has the same compensated coefficient
as its first departure, even if its corrected weight is nonzero. -/
theorem repeated_driver (j v w p xi psi theta t g : R)
    (hj : j=psi*v+xi*p*w)
    (hg : (psi-theta*t)*g+xi*p=0) :
    j-theta*t*v=(psi-theta*t)*(v-w*g) := by grind

end RKResearch.DIRK11OneDirtyHeads
#print axioms RKResearch.DIRK11OneDirtyHeads.dirty_clock_cancels
#print axioms RKResearch.DIRK11OneDirtyHeads.weighted_last
#print axioms RKResearch.DIRK11OneDirtyHeads.grouped_alias_tap
#print axioms RKResearch.DIRK11OneDirtyHeads.repeated_driver
