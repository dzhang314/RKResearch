module

/-! The original-left dormant support scaling and rank-safe ordinary residue. -/@[expose] public section
namespace RKResearch.ERK11Dormant8CentralForwardLiveArithmetic
open Lean.Grind

theorem leftCalibrationKillsStageRead {R : Type} [CommRing R]
    (a f s : R) (h : a*f=-(s^2*(s-a))) :
    s^2*(s-a)^2+a*(s-a)*f=0 := by
  calc
    _ = (s-a)*(s^2*(s-a)+a*f) := by grind
    _ = 0 := by rw [h] <;> grind

theorem soleDormantSupportClearing {R : Type} [CommRing R]
    (a H S AR BR QH Qd v r dh D : R)
    (hV : v*H^4=S^2*(S-a*H)^2)
    (hR : r*AR*H^5=AR*QH-BR*Qd)
    (hD : D*a^5*AR*H^9=dh*S*(S-a*H))
    (paid : v*r=D) :
    S*(S-a*H)*(a^5*S*(S-a*H)*(AR*QH-BR*Qd)-dh)=0 := by
  have h : a^5*(S^2*(S-a*H)^2)*(AR*QH-BR*Qd)=dh*S*(S-a*H) := by
    calc
      _ = a^5*(v*H^4)*(r*AR*H^5) := by rw [hV,hR]
      _ = (v*r)*a^5*AR*H^9 := by grind
      _ = _ := by rw [paid,hD]
  calc
    _ = a^5*(S^2*(S-a*H)^2)*(AR*QH-BR*Qd)-dh*S*(S-a*H) := by grind
    _ = 0 := by rw [h] <;> grind

theorem centralForwardFactorDegrees :
    134+2*2+2*3+4+4*4+4*8+8*156+11*3+11*4+12*7+48+57*6+66+120+138+1147
      =(3466:Nat) ∧ 21*84+98*18=(3528:Nat) := by decide

theorem reducedResidualsWithZeroPairPivot :
    ((28*0-21 : Int)%41)=20 ∧ ((28*36-38 : Int)%41)=27 ∧
    ((0*38-36*21 : Int)%41)=23 := by decide

end RKResearch.ERK11Dormant8CentralForwardLiveArithmetic
#print axioms RKResearch.ERK11Dormant8CentralForwardLiveArithmetic.leftCalibrationKillsStageRead
#print axioms RKResearch.ERK11Dormant8CentralForwardLiveArithmetic.soleDormantSupportClearing
#print axioms RKResearch.ERK11Dormant8CentralForwardLiveArithmetic.centralForwardFactorDegrees
#print axioms RKResearch.ERK11Dormant8CentralForwardLiveArithmetic.reducedResidualsWithZeroPairPivot
