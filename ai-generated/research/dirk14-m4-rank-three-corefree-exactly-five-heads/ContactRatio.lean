module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.FivePrefix
open Lean.Grind
variable {R : Type} [CommRing R]

theorem pool_refund (Q g P T U : R) (h : (Q-g)*T+P*Q*U=0) :
    Q*(T+P*U)=g*T := by
  calc
    _ = (Q-g)*T+P*Q*U+g*T := by clear h; grind only
    _ = _ := by rw [h]; grind only

theorem ratio_cancel (Q g Ω A B T H : R)
    (h₁ : Q*(Ω*A)=g*T) (h₂ : Q*(Ω*B)=g*H) :
    Ω*Q*(T*B-H*A)=0 := by
  calc
    _ = T*(Q*(Ω*B))-H*(Q*(Ω*A)) := by clear h₁ h₂; grind only
    _ = _ := by rw [h₁,h₂]; grind only

end RKResearch.DIRK14.M4.FivePrefix
#print axioms RKResearch.DIRK14.M4.FivePrefix.pool_refund
#print axioms RKResearch.DIRK14.M4.FivePrefix.ratio_cancel

end
