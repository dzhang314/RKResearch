module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroDisjoint

open Lean.Grind

theorem fiveHeadHankel {K : Type} [CommRing K]
    (mu₀ mu₁ mu₂ r : K)
    (h₁ : mu₁=r*mu₀) (h₂ : mu₂=r*mu₁) :
    mu₀*mu₂-mu₁*mu₁=0 := by
  rw [h₂,h₁]
  grind only

theorem quadraticMoment {K : Type} [CommRing K]
    (mu₀ mu₁ mu₂ k₁ k₂ z j₀ j₁ : K)
    (q0 : j₀=k₁+z*(z+k₂)) (q1 : j₁=z+k₂) :
    mu₂+j₁*mu₁+j₀*mu₀
      = mu₀*z*z+(mu₁+k₂*mu₀)*z+mu₂+k₂*mu₁+k₁*mu₀ := by
  rw [q0,q1]
  grind only

theorem complementByUnit {K : Type} [CommRing K]
    (ka kc g u c v Cinv Uinv : K)
    (h : ka*kc=c*g) (ha : ka=v*u)
    (hc : v*Cinv=1) (hu : u*Uinv=1) :
    kc=(g*Uinv)*(c*Cinv) := by
  calc
    kc = (u*Uinv)*(v*Cinv)*kc := by rw [hc,hu]; grind only
    _ = (ka*kc)*(Uinv*Cinv) := by rw [ha]; grind only
    _ = _ := by rw [h]; grind only

end RKResearch.DIRK14.M5GammaZeroDisjoint

#print axioms RKResearch.DIRK14.M5GammaZeroDisjoint.fiveHeadHankel
#print axioms RKResearch.DIRK14.M5GammaZeroDisjoint.quadraticMoment
#print axioms RKResearch.DIRK14.M5GammaZeroDisjoint.complementByUnit
