module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateEarly

open Lean.Grind

private theorem cancelRight {K : Type} [Field K] (a b : K)
    (hs : b≠0) (h : a*b=0) : a=0 := by
  have hu : b*b⁻¹=1 := Field.mul_inv_cancel hs
  calc
    a = (a*b)*b⁻¹ := by grind only
    _ = 0 := by rw [h]; grind only

theorem duplicateAdvanceCorrection {K : Type} [CommRing K]
    (nd m d K0 dj ρ σ : K)
    (adv : nd=ρ*m+σ*d) (normal : ρ=K0*dj) :
    nd-K0*m*dj=σ*d := by
  grind only

theorem quadraticInterpolationResidual {K : Type} [CommRing K]
    (u y h : K) (interpolation : h*y=u) :
    h*y^2-u^2=u*(y-u) := by
  grind only

theorem twoTapElimination {K : Type} [Field K]
    (z t a b : K) (distinct : z≠t)
    (lower : a+b=0) (upper : z*a+t*b=0) :
    a=0 ∧ b=0 := by
  have hdiff : z-t≠0 := by
    intro h
    exact distinct (by grind only)
  have hprod : a*(z-t)=0 := by grind only
  have ha := cancelRight _ _ hdiff hprod
  exact ⟨ha, by grind only⟩

theorem mutualHalfConstraint {K : Type} [CommRing K]
    (z t : K) (h1 : 2*t=z) (h2 : 2*z=t) :
    3*t=0 := by
  grind only

/-- The cleared quartic primitive cannot vanish at the preceding
    cubic half-clock cut, over the reals or any characteristic-zero field. -/
theorem quarticAtHalf {K : Type} [CommRing K] (θ a z : K)
    (half : θ=2*z) :
    2*(θ^3*(-3*θ^2+5*θ*(a+z)-10*a*z)) = -(θ^5) := by
  rw [half]
  grind only

end RKResearch.DIRK14.M5HighHeadDegenerateEarly

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateEarly.duplicateAdvanceCorrection
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateEarly.quadraticInterpolationResidual
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateEarly.twoTapElimination
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateEarly.quarticAtHalf
