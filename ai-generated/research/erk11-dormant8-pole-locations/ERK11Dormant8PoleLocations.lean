module

/-! Cleared two-orientation pole equations and exact projection ledgers.
Width ingress and characteristic-zero saturation are in the companion proof. -/@[expose] public section
namespace RKResearch.ERK11Dormant8PoleLocations
open Lean.Grind

theorem pairedPole {R : Type} [CommRing R]
    (κ κi x l₀ l₁ r₀ r₁ : R) (hu : κi*κ=1)
    (hProject : l₀+l₁*x=κ*(r₀+r₁*(1-x)))
    (h : l₀+l₁*x=0) : r₀+r₁*(1-x)=0 := by
  have hzero : κ*(r₀+r₁*(1-x))=0 := hProject.symm.trans h
  calc
    _ = κi*(κ*(r₀+r₁*(1-x))) := by grind
    _ = 0 := by rw [hzero]; grind

theorem partialFractionsPole {R : Type} [CommRing R]
    (α γ p₁ x ξ d m : R)
    (h : m*d=(α*γ*p₁)*(x-ξ)) : m*d=(α*γ*p₁)*x-(α*γ*p₁)*ξ := by
  rw [h]
  grind

/-- The actual two-state plateau determinant and the pole value determine
    the sign of the product of the two actual inputs to the late carrier. -/
theorem plateauFeedProduct {R : Type} [CommRing R]
    (α γ p q δ f g d hullX hullPole qPole lam : R)
    (hp : p*q=α^2*δ)
    (hd : δ*d^2*(f-g)^2=γ^2*lam*hullX)
    (hPole : lam*hullPole= -qPole^2) :
    p*q*d^2*(f-g)^2*hullPole= -(α*γ*qPole)^2*hullX := by
  calc
    _ = α^2*(δ*d^2*(f-g)^2)*hullPole := by rw [hp]; grind
    _ = α^2*γ^2*(lam*hullPole)*hullX := by rw [hd]; grind
    _ = _ := by rw [hPole]; grind

theorem exactLedgers :
    (108+4*2+4*2+8*130+11*2+12+12+12*9+15+57*6+1480 : Nat)=3155 ∧
    96+4*2+4*2+8*130+11+12*2+12*2+12*12+15*2+57*6+1448=3175 ∧
    144+4*2+4*2+8*169+11*2+12*2+12*2+12*12+15*2+57*9+1785=4054 ∧
    108+4*2+4*2+8*130+11*2+12+12+12*9+15+57*6+1528=3203 ∧
    96+4*2+4*2+8*130+11+12*2+12*2+12*12+15*2+57*6+1502=3229 ∧
    52*34+35*41=3203 ∧ 40*44+47*31=3217 ∧ 51*43+47*41=4120 ∧
    51*34+37*41=3251 ∧ 40*43+47*33=3271 := by decide

theorem ordinaryLargeFields :
    ((16*13-5:Int)%29)=0 ∧ ((16*2-26:Int)%29)=6 ∧
    ((39*18-27:Int)%67)=5 ∧ ((39*12-66:Int)%67)=0 ∧
    ((19*36-36:Int)%41)=33 ∧ ((19*33-36:Int)%41)=17 ∧
    ((25*21-8:Int)%41)=25 ∧ ((25*11-0:Int)%41)=29 ∧
    ((30*8-18:Int)%47)=34 ∧ ((30*24-35:Int)%47)=27 := by decide
end RKResearch.ERK11Dormant8PoleLocations
#print axioms RKResearch.ERK11Dormant8PoleLocations.pairedPole
#print axioms RKResearch.ERK11Dormant8PoleLocations.partialFractionsPole
#print axioms RKResearch.ERK11Dormant8PoleLocations.exactLedgers
#print axioms RKResearch.ERK11Dormant8PoleLocations.ordinaryLargeFields
#print axioms RKResearch.ERK11Dormant8PoleLocations.plateauFeedProduct
