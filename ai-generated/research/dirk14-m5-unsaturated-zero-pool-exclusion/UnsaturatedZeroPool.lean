module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.UnsaturatedZeroPool

open Lean.Grind

/-- Use the paid square and mixed product, without assigning the
    product of the cubic and the numerical head a lower grade. -/
theorem mixedRefund {K : Type} [CommRing K]
    (h w k v a b g : K) (hv : v = w + a*h + b*k)
    (hg : h*v = g) :
    h*w = g - a*(h*h) - b*(h*k) := by
  grind only

private theorem cancelRightZero {K : Type} [Field K]
    (a b : K) (hb : b ≠ 0) (h : a*b = 0) : a = 0 := by
  have hu : b*b⁻¹=1 := Field.mul_inv_cancel hb
  calc
    a = (a*b)*b⁻¹ := by grind only
    _ = 0 := by rw [h]; grind only

/-- Three observed values of one monic local square are not
    three distinct physical amplitudes. -/
theorem quadraticAtMostTwo {K : Type} [Field K]
    (l m x y z : K) (hxy : x ≠ y)
    (hx : x*x+l*x+m=0) (hy : y*y+l*y+m=0) (hz : z*z+l*z+m=0) :
    z=x ∨ z=y := by
  have hf : (x+y+l)*(x-y)=0 := by grind only
  have hd : x-y ≠ 0 := by
    intro he
    exact hxy (by grind only)
  have hxl : x+y+l=0 := cancelRightZero _ _ hd hf
  have hp : (z-x)*(z-y)=0 := by grind only
  by_cases hh : z-y=0
  · exact Or.inr (by grind only)
  · have he := cancelRightZero _ _ hh hp
    exact Or.inl (by grind only)

/-- The two genuinely different classes of detection, the clean
    origin and a signed exceptional amplitude, kill the affine part. -/
theorem affineDetected {K : Type} [Field K]
    (a b t W0 Wt : K) (ht : t ≠ 0) (h0 : W0 ≠ 0) (hq : Wt ≠ 0)
    (e0 : a*W0=0) (e1 : (a+b*t)*Wt=0) :
    a=0 ∧ b=0 := by
  have ha := cancelRightZero _ _ h0 e0
  have he := cancelRightZero _ _ hq e1
  have hb : b*t=0 := by grind only
  exact ⟨ha, cancelRightZero _ _ ht hb⟩

/-- A true grade-ten localized read with nonzero head pairing
    forces the genuine grade-three reverse mark to be invisible. -/
theorem forceInvisible {K : Type} [Field K] (u q d a : K)
    (hu : u=0) (hd : d=0) (hq : q≠0) (h : d=u+a*q) : a=0 := by
  have hp : a*q=0 := by grind only
  exact cancelRightZero _ _ hq hp

/-- The total is a count of observed classes, not of rows with
    nonzero physical ordinary weights. -/
theorem classCount (g h k t extra : Nat)
    (hg : 14 ≤ g) (hh : 1 ≤ h) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (he : 1 ≤ extra) (hc : g+h+k+t+extra ≤ 19) :
    g=14 ∧ h=1 ∧ k=2 ∧ t=1 ∧ extra=1 := by
  omega

def thirdLaw {K : Type} [CommRing K] (a b c : K) : K :=
  c*(a*a+b*b-4*a*b)+a*b*(a+b)

/-- The cubic-line calculation can be restored to the actual
    clock units, even for a negative cubic clock. -/
theorem thirdLawHomogeneous {K : Type} [CommRing K] (s a b c : K) :
    thirdLaw (s*a) (s*b) (s*c)=s*s*s*thirdLaw a b c := by
  unfold thirdLaw
  grind only

end RKResearch.DIRK14.M5.UnsaturatedZeroPool

#print axioms RKResearch.DIRK14.M5.UnsaturatedZeroPool.mixedRefund
#print axioms RKResearch.DIRK14.M5.UnsaturatedZeroPool.quadraticAtMostTwo
#print axioms RKResearch.DIRK14.M5.UnsaturatedZeroPool.affineDetected
#print axioms RKResearch.DIRK14.M5.UnsaturatedZeroPool.forceInvisible
#print axioms RKResearch.DIRK14.M5.UnsaturatedZeroPool.classCount
#print axioms RKResearch.DIRK14.M5.UnsaturatedZeroPool.thirdLawHomogeneous
