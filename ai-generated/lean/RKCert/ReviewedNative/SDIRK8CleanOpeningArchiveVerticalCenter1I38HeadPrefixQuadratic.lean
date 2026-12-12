module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FourthWordHead
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two front marks give a quadratic read of the following three
terminal slots. This reduces no concrete suffix or clock pair. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord

variable {R : Type*} [CommRing R]

def i38HeadQuadratic (a b : Pair R) (s₀ s₁ s₂ : R) : R :=
  a.x*b.x*s₀-(a.z*b.x+a.x*b.z)*s₁+2*a.z*b.z*s₂

theorem i38_read_terminal_two_front (g : R) (a b : Pair R)
    (w : List (Option (Pair R))) (F : ℕ→R) :
    readTerminal g (some a::some b::w) F 0=
      i38HeadQuadratic a b (readTerminal g w F 0) (readTerminal g w F 1)
        (readTerminal g w F 2) := by
  simp only [readTerminal,Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one,one_mul,i38HeadQuadratic]
  ring

theorem i38_head_center_one_moment (g : R) (j : ℕ) :
    moment (rearHead g (1:R)) j=2*g*(mass (j+2):R) := by
  have x₀ : a0 g (1:R)=0 := by simp [a0]
  have x₁ : a1 g (1:R)=2*g := by unfold a1; ring
  have x₂ : a2 (1:R)=0 := by simp [a2]
  simp [moment,dotFour,rearHead,x₀,x₁,x₂,basisMoment]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
