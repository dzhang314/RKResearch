module

public import Init

/-! Generic coefficient identity and cancellation for two terminal
ordinary columns of a strict projected clock matrix. -/

@[expose] public section
namespace RKCert.ERK10MixedProjectedTerminal

open Lean

variable {F : Type} [Grind.CommRing F]

set_option maxHeartbeats 0

theorem terminalFactor (r s x z : F) :
    (r*x^3*(3*x-4*z)+s*z^4) - z*(r*x^2*(2*x-3*z)+s*z^3)
      = 3*r*x^2*(x-z)^2 := by
  grind only

theorem terminalPairEquations (r s x z a₁ a₂ a₃ : F)
    (h₁ : 2*a₁=r*x^2-s*z^2) (h₂ : 3*a₂=r*x^3-s*z^3)
    (h₃ : 4*a₃=r*x^4-s*z^4) (i₂ : a₂=z*a₁) (i₃ : a₃=z*a₂) :
    r*x^2*(2*x-3*z)+s*z^3=0 ∧ r*x^3*(3*x-4*z)+s*z^4=0 := by
  constructor
  · calc
      r*x^2*(2*x-3*z)+s*z^3 =
          2*(r*x^3-s*z^3)-3*z*(r*x^2-s*z^2) := by grind only
      _ = 0 := by rw [← h₂, ← h₁, i₂]; grind only
  · calc
      r*x^3*(3*x-4*z)+s*z^4 =
          3*(r*x^4-s*z^4)-4*z*(r*x^3-s*z^3) := by grind only
      _ = 0 := by rw [← h₃, ← h₂, i₃]; grind only

theorem terminalZeroMasses (r s x z a₁ a₂ a₃ : F)
    (mulSplit : ∀ a b : F, a*b=0 → a=0 ∨ b=0)
    (paid : (3:F)≠0) (hx : x≠0) (hz : z≠0) (hxz : x-z≠0)
    (h₁ : 2*a₁=r*x^2-s*z^2) (h₂ : 3*a₂=r*x^3-s*z^3)
    (h₃ : 4*a₃=r*x^4-s*z^4) (i₂ : a₂=z*a₁) (i₃ : a₃=z*a₂) :
    r=0 ∧ s=0 := by
  have hp := terminalPairEquations r s x z a₁ a₂ a₃ h₁ h₂ h₃ i₂ i₃
  have hprod : 3*r*x^2*(x-z)^2=0 := by
    rw [← terminalFactor r s x z, hp.1, hp.2]
    grind only
  have hx2 : x^2≠0 := by
    intro he
    have hz0 : x*x=0 := by grind only
    exact (mulSplit x x hz0).elim hx hx
  have hxz2 : (x-z)^2≠0 := by
    intro he
    have hz0 : (x-z)*(x-z)=0 := by grind only
    exact (mulSplit (x-z) (x-z) hz0).elim hxz hxz
  have h3rx : 3*r*x^2=0 := (mulSplit _ _ hprod).resolve_right hxz2
  have h3r : 3*r=0 := (mulSplit _ _ h3rx).resolve_right hx2
  have hr := (mulSplit _ _ h3r).resolve_left paid
  have hs0 : s*z^3=0 := by have he := hp.1; rw [hr] at he; grind only
  have hz3 : z^3≠0 := by
    intro he
    have hzz0 : (z*z)*z=0 := by grind only
    have hzz := (mulSplit _ _ hzz0).resolve_right hz
    exact (mulSplit _ _ hzz).elim hz hz
  exact ⟨hr, (mulSplit _ _ hs0).resolve_right hz3⟩

end RKCert.ERK10MixedProjectedTerminal

#print axioms RKCert.ERK10MixedProjectedTerminal.terminalFactor
#print axioms RKCert.ERK10MixedProjectedTerminal.terminalPairEquations
#print axioms RKCert.ERK10MixedProjectedTerminal.terminalZeroMasses
