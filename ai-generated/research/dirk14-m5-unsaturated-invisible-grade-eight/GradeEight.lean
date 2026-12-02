module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.UnsaturatedGradeEight

open Lean.Grind

private theorem cancelRightZero {K : Type} [Field K]
    (x y : K) (hy : y ≠ 0) (h : x*y=0) : x=0 := by
  have hu : y*y⁻¹=1 := Field.mul_inv_cancel hy
  calc
    x = (x*y)*y⁻¹ := by grind only
    _ = 0 := by rw [h]; grind only

/-- Exact complementary-class square with actual coordinate amplitudes. -/
theorem complementSquare {K : Type} [CommRing K]
    (p a v w : K) (hp : p=v+w-a*v*w) :
    p-w=v*(1-a*w) ∧ p-v=w*(1-a*v) := by
  grind only

/-- The two pole observations cancel the extra grade-eight coefficient. -/
theorem twoPoleRefund {K : Type} [Field K]
    (t nu d1 d2 : K) (hn : d1 ≠ d2)
    (h1 : t+nu*d1=0) (h2 : t+nu*d2=0) :
    nu=0 ∧ t=0 := by
  have hne : d1-d2 ≠ 0 := by
    intro h
    exact hn (by grind only)
  have hz : nu*(d1-d2)=0 := by grind only
  have hv := cancelRightZero _ _ hne hz
  exact ⟨hv, by grind only⟩

/-- A single observation leaves the actual v-value as the exact debit. -/
theorem onePoleDebit {K : Type} [CommRing K]
    (t nu mu G p v d : K) (hd : d=mu*G*(p-v))
    (hz : t+nu*d=0) :
    t+nu*mu*G*p=nu*mu*G*v := by grind only

/-- Cleared square lemma: no sign or denominator has been suppressed. -/
theorem squareWithDebit {K : Type} [CommRing K]
    (e t d nu c : K) (h : e=t*d) (hs : -t*e=nu*c) :
    e*e+nu*c*d=0 := by
  grind only

/-- The exceptional-only last interval cannot meet the affine nested
    commutator's leading and constant coefficient reads. -/
theorem lonePoleAffine {K : Type} [Field K]
    (u S z la : K) (hu : u ≠ 0) (hz : z ≠ la)
    (h1 : (1-u)*S=u)
    (h0 : (1-u)*(z*u-S*la)+z*u*u=0) : False := by
  have hh : (z-la)*u=0 := by grind only
  exact hz (by grind only [cancelRightZero _ _ hu hh])

/-- The first two clean ratios determine the reverse marker, without
    identifying its root with the forward pole. -/
theorem affineMarkerRelation {K : Type} [CommRing K]
    (a b A B u v : K) (h : A*(u+v*b)+B*(u+v*a)=0) :
    (A+B)*u+(b*A+a*B)*v=0 := by grind only

end RKResearch.DIRK14.M5.UnsaturatedGradeEight

#print axioms RKResearch.DIRK14.M5.UnsaturatedGradeEight.complementSquare
#print axioms RKResearch.DIRK14.M5.UnsaturatedGradeEight.twoPoleRefund
#print axioms RKResearch.DIRK14.M5.UnsaturatedGradeEight.onePoleDebit
#print axioms RKResearch.DIRK14.M5.UnsaturatedGradeEight.squareWithDebit
#print axioms RKResearch.DIRK14.M5.UnsaturatedGradeEight.lonePoleAffine
#print axioms RKResearch.DIRK14.M5.UnsaturatedGradeEight.affineMarkerRelation
