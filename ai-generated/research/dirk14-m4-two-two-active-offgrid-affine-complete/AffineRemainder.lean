module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4AffineRemainder

open Lean.Grind

variable {R : Type} [CommRing R]

theorem cleanGradeRefund (x σ τ G S P S₂ s c lam ω K B U H : R)
    (terminal : G+S*P=ω*(x-σ)*K)
    (split : S=(x-σ)*S₂+s) (slope : (τ-σ)*c=s)
    (anchor : σ*lam=c) (b : B=S₂+c) (u : U=ω*K-P*B)
    (h : H=U-lam*(x-τ)*P) :
    x*H-G=σ*H-lam*x*((x-τ)*P) := by
  have h₁ : (x-σ)*U=G-c*(x-τ)*P := by
    rw [u,b]
    have hs := congrArg (fun z : R => z*P) split
    have hc := congrArg (fun z : R => z*P) slope
    grind only
  have h₂ := congrArg (fun z : R => (x-σ)*z) h
  have h₃ := congrArg (fun z : R => z*(x-τ)*P) anchor
  grind only

theorem shadowComparison (x σ ξ G S P m ω Ω K B F : R)
    (terminal : G+S*P=ω*(x-σ)*K)
    (head : K=(x-ξ)*Ω) (shadow : F=ω*m*Ω-P*B) :
    (x-σ)*(x-ξ)*F=m*G+P*(m*S-(x-σ)*(x-ξ)*B) := by
  have hh := congrArg (fun z : R => ω*(x-σ)*m*z) head
  have ht := congrArg (fun z : R => m*z) terminal
  have hf := congrArg (fun z : R => (x-σ)*(x-ξ)*z) shadow
  grind only

theorem specialCleanValue (σ τ g s p ω K lam H : R)
    (cancelled : g+s*p=ω*K) (scale : lam*σ*(τ-σ)=s)
    (h : H=g-lam*σ*(σ-τ)*p) :
    H=ω*K := by
  have hs := congrArg (fun z : R => z*p) scale
  grind only

theorem zeroCenterRefund (x Pₛ P₀ D G H : R)
    (g : G=x*D) (h : H=Pₛ-P₀*D) :
    x*H+P₀*G=x*Pₛ := by
  have hg := congrArg (fun z : R => P₀*z) g
  have hh := congrArg (fun z : R => x*z) h
  grind only

theorem squarePivot (d α : R) :
    d*α-d*α-d*d*α = -d*d*α := by grind only

theorem gradeLedger :
    (6:Nat)=4+2 ∧ 6=5+1 ∧ 7=6+1 ∧ 8=6+2 ∧ 9=7+2 := by decide

end RKResearch.DIRK14.M4AffineRemainder

#print axioms RKResearch.DIRK14.M4AffineRemainder.cleanGradeRefund
#print axioms RKResearch.DIRK14.M4AffineRemainder.shadowComparison
#print axioms RKResearch.DIRK14.M4AffineRemainder.specialCleanValue
#print axioms RKResearch.DIRK14.M4AffineRemainder.zeroCenterRefund
