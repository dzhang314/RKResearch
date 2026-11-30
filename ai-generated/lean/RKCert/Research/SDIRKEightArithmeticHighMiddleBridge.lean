module

/-! Scalar gates behind the four-read rank and exact 2 × 2 middle bridge. -/@[expose] public section
namespace RKCert.Research.SDIRKEightArithmeticHighMiddleBridge
universe w
variable {R : Type w} [Lean.Grind.CommRing R]

theorem distinct_fourth_rank (a w x g T J Q : R)
    (noZero : ∀ v u : R, v*u=0 → v=0 ∨ u=0)
    (ha : a ≠ 0) (hx : x ≠ 0) (h₁ : x ≠ w) (h₂ : x ≠ 2*w)
    (cubic : J-Q*T=a*x*(x-w)*(x-2*w))
    (fourth : (Q-1)*g=J-T) : g≠T := by
  intro he
  have hz : J-Q*T=0 := by grind
  rw [cubic] at hz
  have rz : a*x*(x-w)=0 := (noZero _ _ hz).resolve_right (by grind)
  have qz : a*x=0 := (noZero _ _ rz).resolve_right (by grind)
  exact ha ((noZero _ _ qz).resolve_right hx)

theorem two_cross_determinant (J a b c d : R)
    (hf : a*J+b=0) (hr : c*J+d=0) : b*c-a*d=0 := by
  have h : b*c-a*d=c*(a*J+b)-a*(c*J+d) := by grind
  rw [h,hf,hr]
  grind

theorem central_det (d₁₁ d₁₂ d₂₁ d₂₂ h₁₁ h₁₂ h₂₁ h₂₂ k : R)
    (hf₁ : h₁₁=d₁₁) (hf₂ : h₁₂=d₁₂)
    (hs₁ : h₂₁=k*d₁₁+d₂₁) (hs₂ : h₂₂=k*d₁₂+d₂₂) :
    h₁₁*h₂₂-h₁₂*h₂₁=d₁₁*d₂₂-d₁₂*d₂₁ := by
  rw [hf₁,hf₂,hs₁,hs₂]
  grind

theorem central_first_and_second (d₁₁ d₁₂ d₂₁ d₂₂ h₁₁ h₁₂ h₂₁ h₂₂ : R)
    (hf₁ : h₁₁=d₁₁) (hf₂ : h₁₂=d₁₂)
    (hd : h₁₁*h₂₂-h₁₂*h₂₁=d₁₁*d₂₂-d₁₂*d₂₁)
    (hi : ∃ k : R, k*(d₁₁*d₂₂-d₁₂*d₂₁)=1) :
    ∃ v : R, h₂₁=v*d₁₁+d₂₁ ∧ h₂₂=v*d₁₂+d₂₂ := by
  obtain ⟨k,hk⟩ := hi
  have hz : d₁₁*(h₂₂-d₂₂)-d₁₂*(h₂₁-d₂₁)=0 := by grind
  let v := k*((h₂₁-d₂₁)*d₂₂-(h₂₂-d₂₂)*d₂₁)
  refine ⟨v, ?_⟩
  constructor
  · have e : v*d₁₁=k*(d₁₁*d₂₂-d₁₂*d₂₁)*(h₂₁-d₂₁)-k*d₂₁*(d₁₁*(h₂₂-d₂₂)-d₁₂*(h₂₁-d₂₁)) := by dsimp [v];grind
    rw [e,hk,hz]
    grind
  · have e : v*d₁₂=k*(d₁₁*d₂₂-d₁₂*d₂₁)*(h₂₂-d₂₂)-k*d₂₂*(d₁₁*(h₂₂-d₂₂)-d₁₂*(h₂₁-d₂₁)) := by dsimp [v];grind
    rw [e,hk,hz]
    grind

end RKCert.Research.SDIRKEightArithmeticHighMiddleBridge

#print axioms RKCert.Research.SDIRKEightArithmeticHighMiddleBridge.distinct_fourth_rank
#print axioms RKCert.Research.SDIRKEightArithmeticHighMiddleBridge.two_cross_determinant
#print axioms RKCert.Research.SDIRKEightArithmeticHighMiddleBridge.central_det
#print axioms RKCert.Research.SDIRKEightArithmeticHighMiddleBridge.central_first_and_second
