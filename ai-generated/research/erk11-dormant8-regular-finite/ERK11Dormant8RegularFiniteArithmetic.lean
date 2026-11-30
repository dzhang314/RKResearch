module

/-! Portable scalar homogeneous correction for the actual dormant-8 mass. -/@[expose] public section
namespace RKResearch.ERK11Dormant8RegularFiniteArithmetic
open Lean.Grind

theorem dormantMassHomogeneous {R : Type} [CommRing R]
    (χ a H S s d A : R)
    (hClock : H*s=S)
    (hScale : χ*s*(s-a)=a^5*H^3) :
    χ*(s*(1-s)*(s-a)*(s-d))*H^5*A =
      a^5*H^6*(H-S)*(S-d*H)*A := by
  calc
    _ = (χ*s*(s-a))*H^3*(H-H*s)*(H*s-d*H)*A := by grind
    _ = _ := by rw [hScale,hClock]; grind

theorem ordinaryResidues :
    ((16 : Int) % 17) ≠ 0 ∧ ((11 : Int) % 17) ≠ 0 := by decide

end RKResearch.ERK11Dormant8RegularFiniteArithmetic
#print axioms RKResearch.ERK11Dormant8RegularFiniteArithmetic.dormantMassHomogeneous
#print axioms RKResearch.ERK11Dormant8RegularFiniteArithmetic.ordinaryResidues
