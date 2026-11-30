module

/-! Scalar endpoint-Gram clearing and denominator-free affine product specialization. -/@[expose] public section
namespace RKResearch.ERK11Dormant8TerminalMassArithmetic
open Lean.Grind

theorem endpointMassClearing {R : Type} [CommRing R]
    (b₀ b₁ i₀ i₁ : R)
    (h₀ : i₀*b₀=1) (h₁ : i₁*b₁=1)
    (h : (i₀-36)*(i₁-36)=36) :
    1-36*(b₀+b₁)+1260*b₀*b₁=0 := by
  have hh := congrArg (fun x => (b₀*b₁)*x) h
  grind

theorem affineProductClearing {R : Type} [CommRing R]
    (A B h χ₀ χ₁ : R)
    (hA : B*h=A) (hz : χ₀+χ₁*h=0) :
    B*χ₀+A*χ₁=0 := by
  have hh := congrArg (fun x => B*x) hz
  grind

theorem terminalWitnesses :
    ((8*18-3*23 : Int)%67)=8 ∧
    ((59*50-20*15 : Int)%71)=23 ∧
    ((1-36*(66+57)+1260*66*57 : Int)%67)=66 ∧
    ((1-36*(4+54)+1260*4*54 : Int)%71)=60 := by decide

end RKResearch.ERK11Dormant8TerminalMassArithmetic
#print axioms RKResearch.ERK11Dormant8TerminalMassArithmetic.endpointMassClearing
#print axioms RKResearch.ERK11Dormant8TerminalMassArithmetic.affineProductClearing
#print axioms RKResearch.ERK11Dormant8TerminalMassArithmetic.terminalWitnesses
