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

theorem monic_tape_value (x y : K) :
    monicValue (5*y) (evaluate x ∘ monicTape)=125*twoEndedBackQuartic x y := by
  have p0 : monicTape 0=[625,-3000,5875,-5000,1500] := rfl
  have p1 : monicTape 1=[500,-2400,2900,-1000] := rfl
  have p2 : monicTape 2=[250,-480,235] := rfl
  have p3 : monicTape 3=[20,-24] := rfl
  simp only
    [monicValue,value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedBackQuartic] <;> ring

theorem moment_tape_value_0 {x y u : K}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y) :
    value (5*y) (evaluate x ∘ momentTape0)=
      (4950000:K)*twoEndedBackSlope x y*twoEndedHankelMoment (twoEndedForwardCubic x u) x y 0 := by
  rw [two_ended_cubic_hankel_moment]
  have p0 : momentTape0 0=[-2475000,20064000,-61503750,86625000,-56595000,13860000] := rfl
  have p1 : momentTape0 1=[-3036000,18456900,-29106000,10510500,7392000,-4158000] := rfl
  have p2 : momentTape0 2=[-1062600,-887040,7796250,-8639400,2772000] := rfl
  have p3 : momentTape0 3=[498960,-1372140,1247400,-374220] := rfl
  simp only
    [value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedUnitMonomial,twoEndedBackSlope,twoEndedBackNumerator] at fit ⊢
  linear_combination ((-742500:K)*x^3*y+(495000:K)*x^3+(2475000:K)*x^2*y+(-1856250:K)*x^2+(-2722500:K)*x*y+(2178000:K)*x+(990000:K)*y+(-825000:K))*fit

theorem moment_tape_value_1 {x y u : K}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y) :
    value (5*y) (evaluate x ∘ momentTape1)=
      (4950000:K)*twoEndedBackSlope x y*twoEndedHankelMoment (twoEndedForwardCubic x u) x y 1 := by
  rw [two_ended_cubic_hankel_moment]
  have p0 : momentTape1 0=[-1237500,12870000,-44055000,64968750,-42966000,10395000] := rfl
  have p1 : momentTape1 1=[-2722500,16579200,-26507250,11088000,4389000,-2772000] := rfl
  have p2 : momentTape1 2=[-990000,-434280,5821200,-6271650,1848000] := rfl
  have p3 : momentTape1 3=[415800,-1097712,935550,-249480] := rfl
  simp only
    [value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedUnitMonomial,twoEndedBackSlope,twoEndedBackNumerator] at fit ⊢
  linear_combination ((-495000:K)*x^3*y+(371250:K)*x^3+(1856250:K)*x^2*y+(-1485000:K)*x^2+(-2178000:K)*x*y+(1815000:K)*x+(825000:K)*y+(-4950000/7:K))*fit

theorem moment_tape_value_2 {x y u : K}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y) :
    value (5*y) (evaluate x ∘ momentTape2)=
      (4950000:K)*twoEndedBackSlope x y*twoEndedHankelMoment (twoEndedForwardCubic x u) x y 2 := by
  rw [two_ended_cubic_hankel_moment]
  have p0 : momentTape2 0=[-481250,8497500,-33412500,51711000,-34650000,8316000] := rfl
  have p1 : momentTape2 1=[-2447500,14899500,-23859000,10475850,3049200,-2079000] := rfl
  have p2 : momentTape2 2=[-915750,-198000,4643100,-4934160,1386000] := rfl
  have p3 : momentTape2 3=[356400,-914760,748440,-187110] := rfl
  simp only
    [value,Function.comp_apply,p0,p1,p2,p3,evaluate_cons,evaluate_nil]
  norm_num [twoEndedUnitMonomial,twoEndedBackSlope,twoEndedBackNumerator] at fit ⊢
  linear_combination ((-371250:K)*x^3*y+(297000:K)*x^3+(1485000:K)*x^2*y+(-1237500:K)*x^2+(-1815000:K)*x*y+(10890000/7:K)*x+(4950000/7:K)*y+(-618750:K))*fit

#print axioms monic_tape_value
#print axioms moment_tape_value_0
#print axioms moment_tape_value_1
#print axioms moment_tape_value_2

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
