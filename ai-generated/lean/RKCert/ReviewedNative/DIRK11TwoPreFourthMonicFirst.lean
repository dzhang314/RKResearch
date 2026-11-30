module

/-! Denominator-cleared monic first reverse clock projection. -/@[expose] public section
namespace RKResearch.DIRK11TwoPreFourthMonicFirst
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Literal first clock is scaled to one. This derives the fixed
leading-72 cubic even if intermediate slope-recovery pivots vanish. -/
theorem monic_first_cleared
    (p u ell μ s₂ s₀ : R)
    (hu : 6*u = -5-6*p)
    (hmu : μ=ell+1+p)
    (h3 : (4-12*ell)*p+12*μ=(3-12*ell)*s₂)
    (h0 : 4*μ*u=(1-4*ell)*s₀) :
    72*p^3+(156-72*s₂)*p^2+(80-150*s₂-78*s₀)*p-75*s₂-90*s₀=0 := by
  let l := 1+s₂-p
  let d := 16*p+12-3*s₂
  let m := 12*(1+p)*l-d
  have hld : 12*l*ell+d=0 := by
    calc
      _ = (4-12*ell)*p+12*μ-(3-12*ell)*s₂ := by rw [hmu]; dsimp [l,d]; grind
      _ = _ := by rw [h3]; grind
  have hML : 12*l*μ=m := by
    calc
      _ = 12*l*ell+12*(1+p)*l := by rw [hmu]; grind
      _ = m+(12*l*ell+d) := by dsimp [m]; grind
      _ = _ := by rw [hld]; grind
  have hD : 3*l*(1-4*ell)=3*l+d := by
    calc
      _ = 3*l+d-(12*l*ell+d) := by grind
      _ = _ := by rw [hld]; grind
  have hM0 : m*u=(3*l+d)*s₀ := by
    calc
      _ = 3*l*(4*μ*u) := by rw [←hML]; grind
      _ = _ := by rw [h0,←hD]; grind
  calc
    _ = m*(-5-6*p)-6*((3*l+d)*s₀) := by dsimp [m,l,d]; grind
    _ = 6*(m*u-(3*l+d)*s₀) := by rw [←hu]; grind
    _ = 0 := by rw [hM0]; grind

/-- Possible lost L at an exact parameter is an explicit ordinary
clock regime, not an extra division. -/
theorem lost_first_clock_slope
    (p s₂ : R) (hl : 1+s₂-p=0) (hd : 16*p+12-3*s₂=0) :
    13*s₂+28=0 := by
  calc
    _ = (16*p+12-3*s₂)+16*(1+s₂-p) := by grind
    _ = 0 := by rw [hl,hd]; grind

end RKResearch.DIRK11TwoPreFourthMonicFirst
#print axioms RKResearch.DIRK11TwoPreFourthMonicFirst.monic_first_cleared
#print axioms RKResearch.DIRK11TwoPreFourthMonicFirst.lost_first_clock_slope
