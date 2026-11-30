module

/-! Portable scalar endpoint mass and projection gates for the origin threshold. -/@[expose] public section
namespace RKResearch.ERK11Dormant8Origin36ExitArithmetic
open Lean.Grind

theorem massThreshold {R : Type} [CommRing R]
    (b n d invB : R) (hInv : b*invB=1) (hMass : b*d=n)
    (hThreshold : invB=36) : d-36*n=0 := by
  have hh : invB*(b*d)=invB*n := congrArg (fun x => invB*x) hMass
  grind

theorem dormantPairGeometry {R : Type} [CommRing R]
    (k₁ k₂ α p₁ p₂ : R)
    (h₁ : k₁=α*p₁) (h₂ : k₂=α*p₂) :
    p₂*k₁-p₁*k₂=0 := by grind

theorem originProjectionLedger : 40+8*36+96+204=(628:Nat) := by decide

end RKResearch.ERK11Dormant8Origin36ExitArithmetic
#print axioms RKResearch.ERK11Dormant8Origin36ExitArithmetic.massThreshold
#print axioms RKResearch.ERK11Dormant8Origin36ExitArithmetic.dormantPairGeometry
#print axioms RKResearch.ERK11Dormant8Origin36ExitArithmetic.originProjectionLedger
