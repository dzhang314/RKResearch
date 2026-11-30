module

/-! Portable scalar identities for the dormant-8 equal-clock slope atlas. -/@[expose] public section
namespace RKResearch.ERK11Dormant8SlopeArithmetic
open Lean.Grind

private def det {R : Type} [CommRing R] (a b c : R × R × R) : R :=
  a.1 * (b.2.1*c.2.2-b.2.2*c.2.1) -
  a.2.1 * (b.1*c.2.2-b.2.2*c.1) +
  a.2.2 * (b.1*c.2.1-b.2.1*c.1)

private def row {R : Type} [CommRing R] (d q : R) (a v : R × R × R) :
    R × R × R :=
  (d*a.1-q*v.1, d*a.2.1-q*v.2.1, d*a.2.2-q*v.2.2)

theorem rankOneThreeMinor {R : Type} [CommRing R]
    (d u v w : R) (a b c e : R × R × R) :
    det (row d u a e) (row d v b e) (row d w c e) =
      d^2*(d*det a b c-u*det e b c-v*det a e c-w*det a b e) := by
  unfold det row
  grind

theorem scaledPoolLine {R : Type} [CommRing R]
    (k w h u a b t v e p₀ p₁ : R)
    (hq : b = t*a)
    (hp₀ : t*p₀ = w*(t*u-h*(v-t*e)))
    (hp₁ : t*p₁ = w*(v-t*e)) :
    w*k^2*(u*b-h*(a*v-e*b)) = k^2*b*p₀ ∧
      w*k^2*(a*v-e*b) = k^2*b*p₁ := by
  constructor
  · calc
      _ = k^2*a*(w*(t*u-h*(v-t*e))) := by rw [hq]; grind
      _ = _ := by rw [← hp₀, hq]; grind
  · calc
      _ = k^2*a*(w*(v-t*e)) := by rw [hq]; grind
      _ = _ := by rw [← hp₁, hq]; grind

theorem sameClockClearing {R : Type} [CommRing R]
    (w x e S : R) :
    w*(x*(x-w)*e)-x^2*(x-w)*S = x*(x-w)*(w*e-x*S) := by
  grind

end RKResearch.ERK11Dormant8SlopeArithmetic
#print axioms RKResearch.ERK11Dormant8SlopeArithmetic.rankOneThreeMinor
#print axioms RKResearch.ERK11Dormant8SlopeArithmetic.scaledPoolLine
#print axioms RKResearch.ERK11Dormant8SlopeArithmetic.sameClockClearing
