module

public import RKNoUnitCubicMomentTapeData
public import RKTwoEndedBackwardProjection
public import RKTwoEndedHankelMoments
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Exact interpretation of the cleared cubic moments -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
open RKResearch.Certified.Arithmetic.IntegerTape
open RKResearch.Certified.Arithmetic.Quartic
open scoped Matrix


noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem moment_tape_value_3 {x y u : K}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y) :
    value (5*y) (evaluate x ∘ momentTape3)=
      (4950000:K)*twoEndedBackSlope x y*twoEndedHankelMoment (twoEndedForwardCubic x u) x y 3 := by
  rw [two_ended_cubic_hankel_moment]
  have p0 : momentTape3 0=[0,5678750,-26400000,42817500,-29040000,6930000] := rfl
  have p1 : momentTape3 1=[-2213750,13469500,-21532500,9655800,2310000,-1663200] := rfl
  have p2 : momentTape3 2=[-847000,-64350,3861000,-4070220,1108800] := rfl
  have p3 : momentTape3 3=[311850,-784080,623700,-149688] := rfl
  simp only
    [value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedUnitMonomial,twoEndedBackSlope,twoEndedBackNumerator] at fit ⊢
  linear_combination ((-297000:K)*x^3*y+(247500:K)*x^3+(1237500:K)*x^2*y+(-7425000/7:K)*x^2+(-10890000/7:K)*x*y+(1361250:K)*x+(618750:K)*y+(-550000:K))*fit

theorem moment_tape_value_4 {x y u : K}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y) :
    value (5*y) (evaluate x ∘ momentTape4)=
      (4950000:K)*twoEndedBackSlope x y*twoEndedHankelMoment (twoEndedForwardCubic x u) x y 4 := by
  rw [two_ended_cubic_hankel_moment]
  have p0 : momentTape4 0=[315000,3780000,-21511875,36465000,-24997500,5940000] := rfl
  have p1 : momentTape4 1=[-2016000,12262250,-19552500,8860500,1848000,-1386000] := rfl
  have p2 : momentTape4 2=[-785400,15400,3304125,-3465000,924000] := rfl
  have p3 : momentTape4 3=[277200,-686070,534600,-124740] := rfl
  simp only
    [value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedUnitMonomial,twoEndedBackSlope,twoEndedBackNumerator] at fit ⊢
  linear_combination ((-247500:K)*x^3*y+(1485000/7:K)*x^3+(7425000/7:K)*x^2*y+(-928125:K)*x^2+(-1361250:K)*x*y+(1210000:K)*x+(550000:K)*y+(-495000:K))*fit

theorem moment_tape_value_5 {x y u : K}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y) :
    value (5*y) (evaluate x ∘ momentTape5)=
      (4950000:K)*twoEndedBackSlope x y*twoEndedHankelMoment (twoEndedForwardCubic x u) x y 5 := by
  rw [two_ended_cubic_hankel_moment]
  have p0 : momentTape5 0=[525000,2457000,-17955000,31714375,-21945000,5197500] := rfl
  have p1 : momentTape5 1=[-1848000,11239200,-17873625,8145500,1534500,-1188000] := rfl
  have p2 : momentTape5 2=[-730800,64680,2887500,-3017025,792000] := rfl
  have p3 : momentTape5 3=[249480,-609840,467775,-106920] := rfl
  simp only
    [value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedUnitMonomial,twoEndedBackSlope,twoEndedBackNumerator] at fit ⊢
  linear_combination ((-1485000/7:K)*x^3*y+(185625:K)*x^3+(928125:K)*x^2*y+(-825000:K)*x^2+(-1210000:K)*x*y+(1089000:K)*x+(495000:K)*y+(-450000:K))*fit

#print axioms moment_tape_value_3
#print axioms moment_tape_value_4
#print axioms moment_tape_value_5

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
