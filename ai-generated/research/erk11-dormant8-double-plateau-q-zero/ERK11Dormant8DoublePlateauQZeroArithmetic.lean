module

/-! Scalar guard preservation in the double-plateau zero second-pool proof. -/@[expose] public section
namespace RKResearch.ERK11Dormant8DoublePlateauQZeroArithmetic
open Lean.Grind

theorem doublePlateauRhs {R : Type} [CommRing R]
    (b s a d Rₛ rho Qₛ : R)
    (hr : rho=b*s*(1-s)*(s-a)*(s-d))
    (hq : Qₛ=(s-a)*(s-d)*Rₛ) :
    rho*Qₛ*Rₛ=b*s*(1-s)*(s-a)^2*(s-d)^2*Rₛ^2 := by
  rw [hr,hq]
  grind

theorem plateauProjectionLedger :
    12+4+4*2+8*25+12*2+14+18+57+305=(642:Nat) := by decide

end RKResearch.ERK11Dormant8DoublePlateauQZeroArithmetic
#print axioms RKResearch.ERK11Dormant8DoublePlateauQZeroArithmetic.doublePlateauRhs
#print axioms RKResearch.ERK11Dormant8DoublePlateauQZeroArithmetic.plateauProjectionLedger
