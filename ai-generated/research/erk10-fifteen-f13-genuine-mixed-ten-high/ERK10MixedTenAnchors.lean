module

public import Init

/-! Cleared raw-observer identities for the first three active reverse
rows. All nonzero-weight divisions are external; the zero-weight
second donor keeps its true defect contribution. -/

@[expose] public section
namespace RKCert.ERK10MixedTenAnchors

open Lean
variable {F : Type} [Grind.CommRing F]
set_option maxHeartbeats 0

/-- An inactive receiver sees zero reads on both true defect columns.
Two distinct active ordinates then force their individual raw tap
products to vanish. No weight appears in these equations. -/
theorem inactiveTwoContacts (a b r s : F)
    (h0 : r+s=0) (h1 : a*r+b*s=0) :
    (b-a)*r=0 ∧ (b-a)*s=0 := by
  constructor
  · calc
      (b-a)*r = b*(r+s)-(a*r+b*s) := by grind only
      _ = 0 := by rw [h0,h1]; grind only
  · calc
      (b-a)*s = (a*r+b*s)-a*(r+s) := by grind only
      _ = 0 := by rw [h0,h1]; grind only

theorem inactiveTwoContactsCancel (a b u₁ u₂ k₁ k₂ : F)
    (mulSplit : ∀ r s : F, r*s=0 → r=0 ∨ s=0)
    (hab : b-a≠0) (hu₁ : u₁≠0) (hu₂ : u₂≠0)
    (h0 : k₁*u₁+k₂*u₂=0) (h1 : a*(k₁*u₁)+b*(k₂*u₂)=0) :
    k₁=0 ∧ k₂=0 := by
  have h := inactiveTwoContacts a b (k₁*u₁) (k₂*u₂) h0 h1
  have h₁ := (mulSplit _ _ h.1).resolve_left hab
  have h₂ := (mulSplit _ _ h.2).resolve_left hab
  exact ⟨(mulSplit _ _ h₁).resolve_right hu₁, (mulSplit _ _ h₂).resolve_right hu₂⟩

/-- True second-anchor defects from its sole ordinary nominal donor.
The score of the second active row can be zero. -/
theorem secondAnchorReads (a b wA wB uA uB k S h g j n : F)
    (ha : 2*uA= -a^2*wA) (hs : S=a*wA*k)
    (hb : 2*(S-uB)=b^2*wB)
    (hH : h*uB=k*uA) (hG : 3*(g*uB)=3*a*S-b^3*wB)
    (hJ : 4*(j*uB)=4*a^2*S-b^4*wB)
    (hN : n*uB=a*k*uA) :
    4*(h*uB)= -a*(2*uB+b^2*wB)
      ∧ 6*(g*uB)=3*a*(2*uB+b^2*wB)-2*b^3*wB
      ∧ 4*(j*uB)=2*a^2*(2*uB+b^2*wB)-b^4*wB
      ∧ n*uB=a*(h*uB) := by
  have hS : 2*S=2*uB+b^2*wB := by
    calc
      2*S = 2*(S-uB)+2*uB := by grind only
      _ = 2*uB+b^2*wB := by rw [hb]; grind only
  refine ⟨?_,?_,?_,?_⟩
  · calc
      4*(h*uB) = 2*k*(2*uA) := by rw [hH]; grind only
      _ = -a*(2*S) := by rw [ha,hs]; grind only
      _ = -a*(2*uB+b^2*wB) := by rw [hS]
  · calc
      6*(g*uB)=2*(3*(g*uB)) := by grind only
      _ = 3*a*(2*S)-2*b^3*wB := by rw [hG]; grind only
      _ = _ := by rw [hS]
  · calc
      4*(j*uB)=4*a^2*S-b^4*wB := hJ
      _ = 2*a^2*(2*S)-b^4*wB := by grind only
      _ = _ := by rw [hS]
  · rw [hN,hH]
    grind only

/-- Weighted nominal two-donor solve. Individual weight denominators
appear only in a later conversion of a weighted tap to a raw tap. -/
theorem thirdWeightedDonors (a b lA lB S T : F)
    (hS : S=a*lA+b*lB) (hT : T=a^2*lA+b^2*lB) :
    a*(b-a)*lA=b*S-T ∧ b*(b-a)*lB=T-a*S := by
  rw [hS,hT]
  constructor <;> grind only

/-- At a score-zero donor the true defect still fixes its free tap;
the nominal equations reduce before any weight division. -/
theorem thirdZeroScoreDonor (a b wA uA uB kA kB S T U : F)
    (hS : S=a*wA*kA+b*0*kB) (hT : T=a^2*wA*kA+b^2*0*kB)
    (hU : U=kA*uA+kB*uB) :
    T=a*S ∧ kB*uB=U-kA*uA := by
  rw [hS,hT,hU]
  constructor <;> grind only

end RKCert.ERK10MixedTenAnchors

#print axioms RKCert.ERK10MixedTenAnchors.inactiveTwoContacts
#print axioms RKCert.ERK10MixedTenAnchors.inactiveTwoContactsCancel
#print axioms RKCert.ERK10MixedTenAnchors.secondAnchorReads
#print axioms RKCert.ERK10MixedTenAnchors.thirdWeightedDonors
#print axioms RKCert.ERK10MixedTenAnchors.thirdZeroScoreDonor
