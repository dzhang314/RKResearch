module

/-! Core-only gate for literal fourth chronological repetition and reciprocal laws. -/@[expose] public section
namespace RKCert.Research.SDIRKEightArithmeticHighRepeatFourth
universe w
variable {R : Type w} [Lean.Grind.CommRing R]

theorem repeat_fourth (Q g g' D : R)
    (noZero : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (h : (Q-1)*g=D) (h' : (Q-1)*g'=D) (hne : g≠g') : Q=1 := by
  have hp : (Q-1)*(g-g')=0 := by grind
  have hz : Q-1=0 := (noZero _ _ hp).resolve_right (by grind)
  grind

theorem reciprocal_front (w r : R) (hr : (w-1)*r=1) :
    r^2*(4*w^2+w-2)=3*r^2+9*r+4 := by
  have ht : r*w=r+1 := by grind
  calc
    _ = 4*(r*w)^2+r*(r*w)-2*r^2 := by grind
    _ = _ := by rw [ht]; grind

theorem reciprocal_rearA2 (w r : R) (hr : (w-1)*r=1) :
    r^5*(w^5-9*w^4+14*w^3+16*w^2-6*w-4)
    =12*r^5+37*r^4+14*r^3-12*r^2-4*r+1 := by
  have ht : r*w=r+1 := by grind
  calc
    _ = (r*w)^5-9*r*(r*w)^4+14*r^2*(r*w)^3+16*r^3*(r*w)^2-6*r^4*(r*w)-4*r^5 := by grind
    _ = _ := by rw [ht]; grind

theorem reciprocal_rearA3 (w r : R) (hr : (w-1)*r=1) :
    -r^3*(2*w^3-8*w^2+w+2)=3*r^3+9*r^2+2*r-2 := by
  have ht : r*w=r+1 := by grind
  calc
    _ = -2*(r*w)^3+8*r*(r*w)^2-r^2*(r*w)-2*r^3 := by grind
    _ = _ := by rw [ht]; grind

end RKCert.Research.SDIRKEightArithmeticHighRepeatFourth

#print axioms RKCert.Research.SDIRKEightArithmeticHighRepeatFourth.repeat_fourth
#print axioms RKCert.Research.SDIRKEightArithmeticHighRepeatFourth.reciprocal_front
#print axioms RKCert.Research.SDIRKEightArithmeticHighRepeatFourth.reciprocal_rearA2
#print axioms RKCert.Research.SDIRKEightArithmeticHighRepeatFourth.reciprocal_rearA3
