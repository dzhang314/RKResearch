module

public import Mathlib.Tactic.Ring.Basic

/-! Paid scale-coefficient gates for the mixed-count disjoint chart. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointRank

theorem forward_D_scale_slope {R : Type*} [CommRing R]
    (p q H fp fq ell : R) :
    p*(p-H)*(fq-ell*q)-q*(q-H)*(fp-ell*p) =
      p*(p-H)*fq-q*(q-H)*fp+ell*p*q*(q-p) := by
  ring1

theorem recover_third_D_multiplier {R : Type*} [CommRing R]
    (lam m₀ mH r H : R) (h : lam*m₀*(r-H)=mH*r) :
    (lam*m₀-mH)*r=lam*m₀*H := by
  calc
    (lam*m₀-mH)*r=(lam*m₀*(r-H)-mH*r)+lam*m₀*H := by ring1
    _ = lam*m₀*H := by rw [h, sub_self, zero_add]

end RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointRank
