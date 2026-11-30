module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateSevenHeadLate

open Lean.Grind

/-- The first four Krylov samples of an undetected eigenvector all vanish. -/
theorem hiddenEigenKrylov {K : Type} [CommRing K]
    (e r0 r1 r2 r3 : K) (h0 : r0=0)
    (h1 : r1=e*r0) (h2 : r2=e*r1) (h3 : r3=e*r2) :
    r0=0 ∧ r1=0 ∧ r2=0 ∧ r3=0 := by
  grind only

theorem lateLabelRatio {K : Type} [Field K]
    (m0 m1 z : K) (nz : m0≠0) (h : m1-z*m0=0) :
    z=m1*m0⁻¹ := by
  have hu : m0*m0⁻¹=1 := Field.mul_inv_cancel nz
  calc
    z=(z*m0)*m0⁻¹ := by grind only
    _=m1*m0⁻¹ := by grind only

theorem twoRemaindersDependent {K : Type} [CommRing K]
    (p0 p1 u0 u1 lam : K)
    (h0 : p0+lam*u0=0) (h1 : p1+lam*u1=0) :
    p0*u1-p1*u0=0 := by
  grind only

end RKResearch.DIRK14.M5HighHeadDegenerateSevenHeadLate

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSevenHeadLate.hiddenEigenKrylov
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSevenHeadLate.lateLabelRatio
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSevenHeadLate.twoRemaindersDependent
