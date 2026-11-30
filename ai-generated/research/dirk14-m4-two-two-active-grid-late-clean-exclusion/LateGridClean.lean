module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4LateGridClean

open Lean.Grind

variable {R : Type} [CommRing R]

theorem cleanResidual (g s p ω K α ν H d : R)
    (shape : g+s*p=ω*K) (h : H=α*g+ν*s)
    (ad : H*d=α*p-ν) :
    H*(p-d*g)=ν*ω*K := by
  have he := congrArg (fun z : R => z*p) h
  have ha := congrArg (fun z : R => z*g) ad
  have hs := congrArg (fun z : R => ν*z) shape
  grind only

theorem signedCleanPair (g s α ν H total clean head qw : R)
    (h : H=α*g+ν*s) (pool : g*total+s*qw=0)
    (fold : total=clean+α*head) (slope : ν*head=qw) :
    ν*g*clean= -H*qw := by
  have hp := congrArg (fun z : R => ν*z) pool
  have hf := congrArg (fun z : R => ν*g*z) fold
  have hs := congrArg (fun z : R => g*α*z) slope
  have hh := congrArg (fun z : R => z*qw) h
  grind only

theorem shadowResidual (x ξ a g s p ω K Φ B F α ν H d γ : R)
    (shape : g+s*p=ω*K) (quot : K=(x-ξ)*Φ)
    (f : F=ω*Φ-p*B) (r : s-(x-ξ)*B=γ*x*(x-a))
    (h : H=α*g+ν*s) (dtrue : H*d=α*F+ν*B) :
    H*(x-ξ)*(F-d*g)=ν*ω*K*γ*x*(x-a) := by
  have hb := congrArg (fun z : R => z*B) shape
  have hf := congrArg (fun z : R => s*z) f
  have hq := congrArg (fun z : R => ω*z*B) quot
  have hr := congrArg (fun z : R => ω*Φ*z) r
  have hi : s*F-g*B=ω*Φ*γ*x*(x-a) := by grind only
  have hc := congrArg (fun z : R => (x-ξ)*ν*z) hi
  have hK := congrArg (fun z : R => ν*ω*z*γ*x*(x-a)) quot
  have hh := congrArg (fun z : R => (x-ξ)*F*z) h
  have hd := congrArg (fun z : R => (x-ξ)*g*z) dtrue
  grind only

theorem terminalRefund (x τ P d g G H V : R)
    (gtrue : G=(x-τ)*g)
    (h : H=x*P-τ*d*g) (v : V=x*x*P-τ*τ*d*g) :
    x*H+τ*d*G=V := by
  have h₁ := congrArg (fun z : R => x*z) h
  have h₂ := congrArg (fun z : R => τ*d*z) gtrue
  grind only

end RKResearch.DIRK14.M4LateGridClean

#print axioms RKResearch.DIRK14.M4LateGridClean.cleanResidual
#print axioms RKResearch.DIRK14.M4LateGridClean.signedCleanPair
#print axioms RKResearch.DIRK14.M4LateGridClean.shadowResidual
#print axioms RKResearch.DIRK14.M4LateGridClean.terminalRefund
