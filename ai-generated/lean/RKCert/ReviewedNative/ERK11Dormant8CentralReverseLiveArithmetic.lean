module

/-! Denominator-cleared argument for the literal sole mixed overlap. -/@[expose] public section
namespace RKResearch.ERK11Dormant8CentralReverseLiveArithmetic
open Lean.Grind

theorem oppositeResponseKillsStageRead {R : Type} [CommRing R]
    (b k f s d : R) (h : b*k*f=(1-s)^2*(s-d)) :
    (1-s)^2*(s-d)^2-b*(s-d)*k*f=0 := by
  calc
    _ = (s-d)*((1-s)^2*(s-d)-b*k*f) := by grind
    _ = 0 := by rw [h] <;> grind

theorem soleOverlapClearing {R : Type} [CommRing R]
    (H C z ZD ZN B p v : R)
    (h0 : H=B*p*v) (h1 : C=z*B*p*v) (hz : ZN=z*ZD) :
    H*ZN-C*ZD=0 := by rw [h0,h1,hz] <;> grind

theorem momentScalarExpansion {R : Type} [CommRing R]
    (H S C I₀ I₁ I₂ : R) :
    H*(H*I₂-S*I₁)-C*(H*I₁-S*I₀)=H^2*I₂-H*(S+C)*I₁+S*C*I₀ := by grind

theorem centralReverseFactorDegrees :
    40+2*2+2*3+4*3+4*4+8*26+12*3+12*7+44+56+568=(1074:Nat) ∧
    6*84+98*6=(1092:Nat) := by decide

theorem reducedOrdinaryResidues :
    ((11*59-14 : Int)%61)=25 ∧ ((11*58-46 : Int)%61)=43 ∧
    ((59*46-58*14 : Int)%61)=11 := by decide

end RKResearch.ERK11Dormant8CentralReverseLiveArithmetic
#print axioms RKResearch.ERK11Dormant8CentralReverseLiveArithmetic.oppositeResponseKillsStageRead
#print axioms RKResearch.ERK11Dormant8CentralReverseLiveArithmetic.soleOverlapClearing
#print axioms RKResearch.ERK11Dormant8CentralReverseLiveArithmetic.momentScalarExpansion
#print axioms RKResearch.ERK11Dormant8CentralReverseLiveArithmetic.centralReverseFactorDegrees
#print axioms RKResearch.ERK11Dormant8CentralReverseLiveArithmetic.reducedOrdinaryResidues
