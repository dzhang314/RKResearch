module

/-! The eta-zero rank law and its exact scalar consequences. -/@[expose] public section
namespace RKResearch.ERK11Dormant8EtaZeroArithmetic
open Lean.Grind

theorem clearedTerminalRankAtEtaZero {R : Type} [CommRing R]
    (w e σ K P : R) (h₁ : e*σ = -(6*w)) (h₂ : w*K = -(σ*P)) :
    w*(e*K-6*P) = 0 := by
  calc
    _ = e*(w*K)-6*w*P := by grind
    _ = e*(-(σ*P))-6*w*P := by rw [h₂]
    _ = -(e*σ)*P-6*w*P := by grind
    _ = 0 := by rw [h₁] <;> grind

theorem clearedAtTerminalMass {R : Type} [CommRing R]
    (w e K P chi lam : R) (he : w*(e*K-6*P) = 0) (hc : chi=lam*e) :
    w*(K*chi-6*lam*P) = 0 := by
  rw [hc]
  calc
    _ = lam*(w*(e*K-6*P)) := by grind
    _ = 0 := by rw [he] <;> grind

theorem forwardPrimitiveSquareClearing {R : Type} [CommRing R] (s a : R) :
    48*s^2-120*a*s+80*a^2 = 3*(4*s-5*a)^2+5*a^2 := by grind

theorem exactEtaProjectionDegree :
    129+8*182+12*3+12*3+12*7+15*3+57*6+1332=(3460:Nat) ∧
    22*84+98*17=(3514:Nat) := by decide

theorem actualRightRankResidue :
    ((13+13*8 : Int)%31)=24 ∧
    ((19*24-6*12*13*15 : Int)%31)=25 := by decide

end RKResearch.ERK11Dormant8EtaZeroArithmetic
#print axioms RKResearch.ERK11Dormant8EtaZeroArithmetic.clearedTerminalRankAtEtaZero
#print axioms RKResearch.ERK11Dormant8EtaZeroArithmetic.clearedAtTerminalMass
#print axioms RKResearch.ERK11Dormant8EtaZeroArithmetic.forwardPrimitiveSquareClearing
#print axioms RKResearch.ERK11Dormant8EtaZeroArithmetic.exactEtaProjectionDegree
#print axioms RKResearch.ERK11Dormant8EtaZeroArithmetic.actualRightRankResidue
