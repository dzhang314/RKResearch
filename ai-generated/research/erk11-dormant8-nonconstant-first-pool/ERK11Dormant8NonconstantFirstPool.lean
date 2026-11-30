module

/-! Algebraic cores of the dormant-eight constant-first-pool exclusion.
The exact characteristic-zero resultants and local-field transfers are in the companion
proof. No theorem in this file takes a 17-stage tableau as input. -/@[expose] public section
namespace RKResearch.ERK11Dormant8NonconstantFirstPool
open Lean.Grind

/-- Suppose the true fitted affine slope vanishes. The raw coordinate
    TA−WB vanishes before any primitive pair content is removed. -/
theorem rawSlopeZero {R : Type} [CommRing R]
    (w wi τ t v a b slope : R) (hw : wi*w=1)
    (hτ : b*τ=a) (hs : slope=w*(t*τ-v)) (h0 : slope=0) :
    t*a-v*b=0 := by
  calc
    t*a-v*b = wi*(w*(t*τ-v))*b := by rw [← hτ]; grind
    _ = 0 := by rw [← hs,h0]; grind

/-- An affine slope changes sign upon reflection; no reverse ordinary
    grade-eleven assertion appears in this coefficient calculation. -/
theorem reflectionSlope {R : Type} [CommRing R]
    (r₀ r₁ y : R) : r₀+r₁*(1-y)=(r₀+r₁)+(-r₁)*y := by grind

/-- Once the anchor is known to contain t³ as an exact factor, a unit
    cofactor leaves no other root in that residue disk (field step supplied). -/
theorem tripleUnitCofactor {R : Type} [CommRing R]
    (t q qi : R) (hu : q*qi=1) (hz : t^3*q=0)
    (hn : t^3=0 → t=0) : t=0 := by
  apply hn
  calc
    t^3 = (t^3*q)*qi := by grind
    _ = 0 := by rw [hz]; grind

/-- The degree-eight and degree-nine barycentric leading-coefficient reads are
    zero and one. They expose the linear coefficient as the first unpaid moment. -/
theorem clockEightRead {R : Type} [CommRing R]
    (γ p₀ p₁ m₈ m₉ measured : R) (h₈ : m₈=0) (h₉ : m₉=1)
    (h : measured=γ*(p₀*m₈+p₁*m₉)) : measured=γ*p₁ := by
  rw [h,h₈,h₉]
  grind

theorem exactDegreeLedger :
    144+1762+4*2+4*2+12*2+12*2+15*2+11*3+57*9+12*12+8*169=(4042:Nat) ∧
    51*43+47*41=(4120:Nat) := by decide

theorem wholeRegularOrdinaryFailure :
    ((15*6-10:Int)%17)=12 ∧ ((15*4-15:Int)%17)=11 ∧
    ((6*15-4*10:Int)%17)=16 := by decide

end RKResearch.ERK11Dormant8NonconstantFirstPool
#print axioms RKResearch.ERK11Dormant8NonconstantFirstPool.rawSlopeZero
#print axioms RKResearch.ERK11Dormant8NonconstantFirstPool.reflectionSlope
#print axioms RKResearch.ERK11Dormant8NonconstantFirstPool.tripleUnitCofactor
#print axioms RKResearch.ERK11Dormant8NonconstantFirstPool.clockEightRead
#print axioms RKResearch.ERK11Dormant8NonconstantFirstPool.exactDegreeLedger
#print axioms RKResearch.ERK11Dormant8NonconstantFirstPool.wholeRegularOrdinaryFailure
