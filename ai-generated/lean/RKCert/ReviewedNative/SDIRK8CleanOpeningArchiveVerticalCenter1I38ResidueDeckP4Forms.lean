module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMomentTables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Native short-vector forms for the right middle pair.
The affine rear is computed modulo a supplied cube-zero
bump, without expanding a full table or cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0.ExteriorPencil

variable {R : Type*} [CommRing R]

def i38DeckFrontA0 (u : R) : R := 2*u^2*(u-1)
def i38DeckFrontA1 (u : R) : R := -2*u*(2*u-1)*(u-2)
def i38DeckFrontA2 (u : R) : R := 2*(u-1)^2*(u-2)

def i38DeckFrontForm (g c₀ c₁ c₂ n d : R) : Bool→Vectors R
  | false=>![-c₀*g^3,(c₀-c₁)*g^2,(c₁-c₂)*g,c₂]
  | true=>![-c₀*n*g^2,c₀*d*g^2-c₁*n*g,2*c₁*d*g-c₂*n,3*c₂*d]

theorem i38_p4_front_form (g u n d : R) (b : Bool) :
    historicalForms g u n d b=
      i38DeckFrontForm g (i38DeckFrontA0 u) (i38DeckFrontA1 u) (i38DeckFrontA2 u) n d b := by
  funext i
  cases b <;> fin_cases i <;>
    simp [historicalForms,historicalHead,historicalHop,historicalClock,i38DeckFrontForm,
      i38DeckFrontA0,i38DeckFrontA1,i38DeckFrontA2] <;> ring

def i38DeckRearForm (g w : R) : Vectors R :=
  ![-2*g^3*w-4*g^3*w^2,-2*g^2-2*g^2*w+6*g^2*w^2,2*g+4*g*w,-2*w^2]

theorem i38_p4_affine_rear_form (g w n d : R) (nil : w^3=0) :
    historicalForms g (1+w) n d false=i38DeckRearForm g w := by
  have h₀ : historicalHead g (1+w) 0=2*g^2*(w+2*w^2) := by
    change 2*g^2*(1+w)^2*((1+w)-1)=_
    linear_combination (2*g^2)*nil
  have h₁ : historicalHead g (1+w) 1=2*g+4*g*w-2*g*w^2 := by
    change -2*g*(1+w)*(2*(1+w)-1)*((1+w)-2)=_
    linear_combination (-4*g)*nil
  have h₂ : historicalHead g (1+w) 2= -2*w^2 := by
    change 2*((1+w)-1)^2*((1+w)-2)=_
    linear_combination (2:R)*nil
  funext i
  fin_cases i
  · change -g*historicalHead g (1+w) 0= -2*g^3*w-4*g^3*w^2
    rw [h₀]
    ring
  · change historicalHead g (1+w) 0-g*historicalHead g (1+w) 1=
      -2*g^2-2*g^2*w+6*g^2*w^2
    rw [h₀,h₁]
    ring
  · change historicalHead g (1+w) 1-g*historicalHead g (1+w) 2=2*g+4*g*w
    rw [h₁,h₂]
    ring
  · exact h₂

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
