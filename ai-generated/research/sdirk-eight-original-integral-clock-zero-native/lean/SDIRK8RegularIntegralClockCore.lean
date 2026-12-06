module

public import RKCert.ReviewedNative.SDIRK8RegularCompleteCellTables
public import RKCert.ReviewedNative.SDIRK8NineOriginalRegularClockCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open DepthEight.MarkedCell GradedPathHeight.MiddlePencil SmallProjectiveCubicCut
open ShiftedWords GradedPathHeight
variable {K : Type*}

def mulNine [CommRing K] (c : K) (P : NineCells K) : NineCells K :=fun i j=>c*P i j
def mulTwo [CommRing K] (c : K) (P : Two K) : Two K:=fun i j=>c*P i j

theorem reflected_mul [CommRing K] (c : K) (P : NineCells K) :
    reflected (mulNine c P)=mulNine c (reflected P) := by
  funext i j
  by_cases h : i=1
  · simp only [reflected,mulNine,h,ite_true,mul_sub]
  · simp only [reflected,mulNine,h,ite_false]

theorem shifted_mul [CommRing K] (c : K) (P : NineCells K) (a d : K) :
    shifted (mulNine c P) a d=mulTwo c (shifted P a d) := by
  funext i j
  cases i <;> cases j <;> simp only [shifted,mulNine,mulTwo] <;> ring

theorem scaled_gates [CommRing K] (k : K) (b c t : Two K) (h : Gates b c t) :
    Gates (mulTwo k b) (mulTwo k c) (mulTwo k t) := by
  obtain ⟨z,p,q⟩:=h
  constructor
  · simp only [detTwo,mulTwo] at *
    linear_combination k^2*z
  · simp only [polar,mulTwo] at *
    linear_combination k^2*p
  · simp only [polar,mulTwo] at *
    linear_combination k^2*q

def intCells [CommRing K] (M : Fin 3→Fin 3→Cell) (g U V : K) : NineCells K:=
  reflected fun i j=>value (M i j) g U V

/-- Compact integer-coefficient expression, defined even in positive characteristic;
its vanishing theorem below is for characteristic-zero fields. -/
def integralCofactor [CommRing K] (g U V : K) : K :=
  let p:=intCells cellsStrict g U V
  Segre.gate (strictForm p) (mixedForm (intCells cellsMass g U V) p)
    (mixedForm (intCells cellsClock g U V) p)

end RKResearch.Certified.Graded.DepthNine.RegularClock
