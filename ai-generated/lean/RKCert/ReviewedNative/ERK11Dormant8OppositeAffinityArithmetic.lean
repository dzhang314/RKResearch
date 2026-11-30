module

/-! Cleared two-state elimination and ordinary opposite-affinity arithmetic. -/@[expose] public section
namespace RKResearch.ERK11Dormant8OppositeAffinityArithmetic
open Lean.Grind

theorem twoActualStates {R : Type} [CommRing R] (bf bg f g : R) :
    ((bf*f+bg*g)-f*(bf+bg))*((bf*f^3+bg*g^3)-f*(bf*f^2+bg*g^2)) =
    ((bf*f^2+bg*g^2)-f*(bf*f+bg*g))^2 := by grind

theorem lambdaThroughTwoLineDeterminants {R : Type} [CommRing R]
    (p0 p1 l0 l1 r0 r1 u0 u1 m s z : R)
    (h0 : l0*r0-p0*u0=m*s*z)
    (h1 : l0*r1+l1*r0-(p0*u1+p1*u0)=-(m*(s+z)))
    (h2 : l1*r1-p1*u1=m) :
    (p1*l0-p0*l1)*(p1*r0-p0*r1)=m*(p0+p1*s)*(p0+p1*z) := by
  calc
    _ = p1^2*(l0*r0-p0*u0)-p0*p1*(l0*r1+l1*r0-(p0*u1+p1*u0))+
          p0^2*(l1*r1-p1*u1) := by grind
    _ = p1^2*(m*s*z)-p0*p1*(-(m*(s+z)))+p0^2*m := by rw [h0,h1,h2]
    _ = _ := by grind

theorem eliminateThirdPool {R : Type} [CommRing R]
    (p q c f lam h m gam : R)
    (shape : p*c=q^2-lam*h)
    (ordinary : m*(c-f*q)=gam*lam*(q-f*p)) :
    lam*(gam*p*(q-f*p)+m*h)=m*q*(q-f*p) := by
  have H : m*(q^2-lam*h-f*p*q)=gam*lam*p*(q-f*p) := by
    calc
      _ = m*(p*c-f*p*q) := by rw [shape]
      _ = p*(m*(c-f*q)) := by grind
      _ = _ := by rw [ordinary] <;> grind
  calc
    _ = gam*lam*p*(q-f*p)+lam*m*h := by grind
    _ = m*(q^2-lam*h-f*p*q)+lam*m*h := by rw [H]
    _ = _ := by grind

theorem commonLambdaResultant {R : Type} [CommRing R] (l n₁ n₂ t₁ t₂ : R)
    (h₁ : l*n₁=t₁) (h₂ : l*n₂=t₂) : n₁*t₂-n₂*t₁=0 := by
  rw [← h₁, ← h₂] <;> grind

theorem exactOppositeProjectionDegrees :
    4*3+4*4+8*52+12+12*7+18*2+44+48+620=(1288:Nat) ∧
    4+4*4+4*6+8*52+12*7+48+66+602=(1260:Nat) ∧
    6*84+98*8=(1288:Nat) ∧ 8*84+98*6=(1260:Nat) := by decide

end RKResearch.ERK11Dormant8OppositeAffinityArithmetic
#print axioms RKResearch.ERK11Dormant8OppositeAffinityArithmetic.twoActualStates
#print axioms RKResearch.ERK11Dormant8OppositeAffinityArithmetic.lambdaThroughTwoLineDeterminants
#print axioms RKResearch.ERK11Dormant8OppositeAffinityArithmetic.eliminateThirdPool
#print axioms RKResearch.ERK11Dormant8OppositeAffinityArithmetic.commonLambdaResultant
#print axioms RKResearch.ERK11Dormant8OppositeAffinityArithmetic.exactOppositeProjectionDegrees
