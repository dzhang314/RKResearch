module

public import Init

/-! Cleared chronological y=0 contacts for actual repeated endpoint
rows. No assumption is made that a later endpoint has zero defects. -/

@[expose] public section
namespace RKCert.ERK10MixedRepeatedEndpointScalars

open Lean
variable {F : Type} [Grind.CommRing F]
set_option maxHeartbeats 0

/-- When an endpoint is the second distinct active grade-two ordinate,
the prior nonzero reflected donor a pays its actual four defect reads. -/
theorem secondActiveEndpoint (a w u k s h g j n : F)
    (ha : 2*u= -a^2*w)
    (hs : s=a*w*k)
    (hH : h*s=k*u) (hG : g*s=a*s)
    (hJ : j*s=a^2*s) (hN : n*s=a*k*u) :
    (2*h+a)*s=0 ∧ (g-a)*s=0 ∧ (j-a^2)*s=0 ∧ (2*n+a^2)*s=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · calc
      (2*h+a)*s=2*(h*s)+a*s := by grind only
      _=0 := by
        rw [hH,hs]
        calc
          2*(k*u)+a*(a*w*k)=k*(2*u)+a*(a*w*k) := by grind only
          _=0 := by rw [ha]; grind only
  · calc
      (g-a)*s=g*s-a*s := by grind only
      _=0 := by rw [hG]; grind only
  · calc
      (j-a^2)*s=j*s-a^2*s := by grind only
      _=0 := by rw [hJ]; grind only
  · calc
      (2*n+a^2)*s=2*(n*s)+a^2*s := by grind only
      _=0 := by
        rw [hN,hs]
        calc
          2*(a*k*u)+a^2*(a*w*k)=a*k*(2*u)+a^2*(a*w*k) := by grind only
          _=0 := by rw [ha]; grind only

/-- Interpolating the actual third-grade primitive through the first
nonzero ordinate and an active endpoint gives the cleared third
nonzero-ordinate scalar equation. The endpoint's score is absent only
from the two positive nominal reads, not the actual constant read. -/
theorem nextActiveAfterEndpoint (a c w u s g : F)
    (hG : 3*g=3*a-c) (hS : 2*s=c^2*w+2*u)
    (hT : 3*a*s=c^3*w+3*g*u) :
    2*c*u=c^2*w*(2*c-3*a) := by
  have e : 2*(3*a*s)=3*a*(2*s) := by grind only
  rw [hT,hS] at e
  have g' : 2*(c^3*w+3*g*u)=2*c^3*w+2*(3*g)*u := by grind only
  rw [g',hG] at e
  calc
    2*c*u = 2*c^3*w-3*a*c^2*w -
      ( (2*c^3*w+2*(3*a-c)*u) - 3*a*(c^2*w+2*u) ) := by grind only
    _ = c^2*w*(2*c-3*a) := by rw [e]; grind only

/-- A later endpoint cannot be the first nonzero K u row in a
single-nonzero-ordinate grade-two phase. The physical endpoint score
has no effect on this statement. -/
theorem firstKuNotEndpoint (a b w u v q : F)
    (split : ∀ r s : F, r*s=0 → r=0 ∨ s=0) (two : (2:F)≠0)
    (hy : b=0) (hu : u=0) (hQ : 2*(q-u)=b^2*w)
    (hV : 2*v= -a*q) : v=0 := by
  have hq2 : 2*q=0 := by
    rw [hy,hu] at hQ
    grind only
  have hq := (split _ _ hq2).resolve_left two
  have hv2 : 2*v=0 := by rw [hV,hq]; grind only
  exact (split _ _ hv2).resolve_left two

end RKCert.ERK10MixedRepeatedEndpointScalars

#print axioms RKCert.ERK10MixedRepeatedEndpointScalars.secondActiveEndpoint
#print axioms RKCert.ERK10MixedRepeatedEndpointScalars.nextActiveAfterEndpoint
#print axioms RKCert.ERK10MixedRepeatedEndpointScalars.firstKuNotEndpoint
