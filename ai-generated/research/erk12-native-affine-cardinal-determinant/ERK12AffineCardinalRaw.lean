module
public import ERK12NativeCardinalPairBezout
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Matrix
open scoped Matrix
variable {R : Type*} [CommRing R]

def affineOrderedQuotient (t s : R) : R :=
  s^4+cardinalQ3 t*s^3+cardinalQ2 t*s^2+cardinalQ1 t*s+cardinalQ0 t

theorem affine_ordered_quotient_factor (s t : R) :
    (s-t)*affineOrderedQuotient t s=monicScaledClockD s-monicScaledClockD t := by
  simp only [affineOrderedQuotient,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,monicScaledClockD]
  ring

def affineDelta2 (s t : R) : R := s+t-330
def affineDelta1 (s t : R) : R := s^2+s*t+t^2-330*(s+t)+300*132
def affineDelta0 (s t : R) : R :=
  s^3+s^2*t+s*t^2+t^3-330*(s^2+s*t+t^2)+(300*132)*(s+t)-120*132^2

def affineBase (t : R) : Fin 4 → R :=
  ![20*cardinalQ0 t,10*cardinalQ1 t,5*cardinalQ2 t,2*cardinalQ3 t]

def affineDifference (s t : R) : Fin 4 → R :=
  ![30*affineDelta0 s t,20*affineDelta1 s t,15*affineDelta2 s t,12]

def affineTimesClock (t : R) (u : Fin 4 → R) : Fin 4 → R :=
  ![0-u 3*cardinalQ0 t,u 0-u 3*cardinalQ1 t,u 1-u 3*cardinalQ2 t,u 2-u 3*cardinalQ3 t]

def affineCardinalMatrix (s t : R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => ![affineBase t i,affineTimesClock t (affineBase t) i,
    affineDifference s t i,affineTimesClock t (affineDifference s t) i] j

def affineExpandedDet (s t : R) : R :=
  (-900)*s^6*t^4 + 2376000*s^6*t^3 + (-418770000)*s^6*t^2 + 19994040000*s^6*t
    + (-423403200000)*s^6 + 1800*s^5*t^5 + (-198000)*s^5*t^4 + (-968220000)*s^5*t^3
    + 183396312000*s^5*t^2 + (-9476390880000)*s^5*t + 213207033600000*s^5 + (-3200)*s^4*t^6
    + 825000*s^4*t^5 + (-135630000)*s^4*t^4 + 182886660000*s^4*t^3 + (-33823825992000)*s^4*t^2
    + 1881897066720000*s^4*t + (-44212514860800000)*s^4 + 3800*s^3*t^7 + (-990000)*s^3*t^6
    + 45540000*s^3*t^5 + 19105416000*s^3*t^4 + (-18693930816000)*s^3*t^3 + 3376778518080000*s^3*t^2
    + (-201693025797120000)*s^3*t + 4830815987712000000*s^3 + (-1200)*s^2*t^8 + (-330000)*s^2*t^7
    + 248490000*s^2*t^6 + (-42144300000)*s^2*t^5 + 1630494360000*s^2*t^4 + 1029871046160000*s^2*t^3
    + (-199051328551680000)*s^2*t^2 + 12531158531020800000*s^2*t + (-294527855924121600000)*s^2 + 200*s*t^9
    + (-1947000)*s*t^8 + 1045440000*s*t^7 + (-238281912000)*s*t^6 + 29064225168000*s*t^5
    + (-1922045883120000)*s*t^4 + 31811110404480000*s*t^3 + 5663858509393920000*s*t^2 + (-423643763471892480000)*s*t
    + 9514810143630950400000*s + (-500)*t^10 + 264000*t^9 + 128700000*t^8
    + (-94246416000)*t^7 + 22227230520000*t^6 + (-2701208917440000)*t^5 + 183847597084800000*t^4
    + (-6413946521241600000)*t^3 + 35671422879037440000*t^2 + 4964719212044697600000*t + (-122144817116764569600000)

theorem affine_cardinal_det_expansion (s t : R) :
    (affineCardinalMatrix s t).det = affineExpandedDet s t := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  have hR0 : Fin.succ (0:Fin 3)=1 := by decide
  have hR1 : Fin.succ (1:Fin 3)=2 := by decide
  have hR2 : Fin.succ (2:Fin 3)=3 := by decide
  have hC00 : (0:Fin 4).succAbove (0:Fin 3)=1 := by decide
  have hC01 : (0:Fin 4).succAbove (1:Fin 3)=2 := by decide
  have hC02 : (0:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have hC10 : (1:Fin 4).succAbove (0:Fin 3)=0 := by decide
  have hC11 : (1:Fin 4).succAbove (1:Fin 3)=2 := by decide
  have hC12 : (1:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have hC20 : (2:Fin 4).succAbove (0:Fin 3)=0 := by decide
  have hC21 : (2:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have hC22 : (2:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have hC30 : (3:Fin 4).succAbove (0:Fin 3)=0 := by decide
  have hC31 : (3:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have hC32 : (3:Fin 4).succAbove (2:Fin 3)=2 := by decide
  simp only [hR0,hR1,hR2,hC00,hC01,hC02,hC10,hC11,hC12,hC20,hC21,hC22,hC30,hC31,hC32]
  change (((-1:R)^(0:ℕ))*(20*cardinalQ0 t)*(((20*cardinalQ0 t)-(2*cardinalQ3 t)*cardinalQ1 t)*(15*affineDelta2 s t)*((15*affineDelta2 s t)-(12:R)*cardinalQ3 t)-((20*cardinalQ0 t)-(2*cardinalQ3 t)*cardinalQ1 t)*((20*affineDelta1 s t)-(12:R)*cardinalQ2 t)*(12:R)-(20*affineDelta1 s t)*((10*cardinalQ1 t)-(2*cardinalQ3 t)*cardinalQ2 t)*((15*affineDelta2 s t)-(12:R)*cardinalQ3 t)+(20*affineDelta1 s t)*((20*affineDelta1 s t)-(12:R)*cardinalQ2 t)*((5*cardinalQ2 t)-(2*cardinalQ3 t)*cardinalQ3 t)+((30*affineDelta0 s t)-(12:R)*cardinalQ1 t)*((10*cardinalQ1 t)-(2*cardinalQ3 t)*cardinalQ2 t)*(12:R)-((30*affineDelta0 s t)-(12:R)*cardinalQ1 t)*(15*affineDelta2 s t)*((5*cardinalQ2 t)-(2*cardinalQ3 t)*cardinalQ3 t)) +
    ((-1:R)^(1:ℕ))*(0-(2*cardinalQ3 t)*cardinalQ0 t)*((10*cardinalQ1 t)*(15*affineDelta2 s t)*((15*affineDelta2 s t)-(12:R)*cardinalQ3 t)-(10*cardinalQ1 t)*((20*affineDelta1 s t)-(12:R)*cardinalQ2 t)*(12:R)-(20*affineDelta1 s t)*(5*cardinalQ2 t)*((15*affineDelta2 s t)-(12:R)*cardinalQ3 t)+(20*affineDelta1 s t)*((20*affineDelta1 s t)-(12:R)*cardinalQ2 t)*(2*cardinalQ3 t)+((30*affineDelta0 s t)-(12:R)*cardinalQ1 t)*(5*cardinalQ2 t)*(12:R)-((30*affineDelta0 s t)-(12:R)*cardinalQ1 t)*(15*affineDelta2 s t)*(2*cardinalQ3 t)) +
    ((-1:R)^(2:ℕ))*(30*affineDelta0 s t)*((10*cardinalQ1 t)*((10*cardinalQ1 t)-(2*cardinalQ3 t)*cardinalQ2 t)*((15*affineDelta2 s t)-(12:R)*cardinalQ3 t)-(10*cardinalQ1 t)*((20*affineDelta1 s t)-(12:R)*cardinalQ2 t)*((5*cardinalQ2 t)-(2*cardinalQ3 t)*cardinalQ3 t)-((20*cardinalQ0 t)-(2*cardinalQ3 t)*cardinalQ1 t)*(5*cardinalQ2 t)*((15*affineDelta2 s t)-(12:R)*cardinalQ3 t)+((20*cardinalQ0 t)-(2*cardinalQ3 t)*cardinalQ1 t)*((20*affineDelta1 s t)-(12:R)*cardinalQ2 t)*(2*cardinalQ3 t)+((30*affineDelta0 s t)-(12:R)*cardinalQ1 t)*(5*cardinalQ2 t)*((5*cardinalQ2 t)-(2*cardinalQ3 t)*cardinalQ3 t)-((30*affineDelta0 s t)-(12:R)*cardinalQ1 t)*((10*cardinalQ1 t)-(2*cardinalQ3 t)*cardinalQ2 t)*(2*cardinalQ3 t)) +
    ((-1:R)^(3:ℕ))*(0-(12:R)*cardinalQ0 t)*((10*cardinalQ1 t)*((10*cardinalQ1 t)-(2*cardinalQ3 t)*cardinalQ2 t)*(12:R)-(10*cardinalQ1 t)*(15*affineDelta2 s t)*((5*cardinalQ2 t)-(2*cardinalQ3 t)*cardinalQ3 t)-((20*cardinalQ0 t)-(2*cardinalQ3 t)*cardinalQ1 t)*(5*cardinalQ2 t)*(12:R)+((20*cardinalQ0 t)-(2*cardinalQ3 t)*cardinalQ1 t)*(15*affineDelta2 s t)*(2*cardinalQ3 t)+(20*affineDelta1 s t)*(5*cardinalQ2 t)*((5*cardinalQ2 t)-(2*cardinalQ3 t)*cardinalQ3 t)-(20*affineDelta1 s t)*((10*cardinalQ1 t)-(2*cardinalQ3 t)*cardinalQ2 t)*(2*cardinalQ3 t)))=affineExpandedDet s t
  simp only [affineExpandedDet,affineDelta0,affineDelta1,affineDelta2,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3]
  ring

#print axioms affine_cardinal_det_expansion
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
