module

public import RKNoUnitCubicMomentTapeSemantics0
public import RKNoUnitCubicMomentTapeSemantics1
public import RKNoUnitCubicMomentTapeReduce2
public import RKNoUnitCubicMomentTapeReduce3

import Mathlib.Tactic.Ring

@[expose] public section

/-! # The true two Hankel minors give both literal reduced quartic roots -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
open RKResearch.Certified.Arithmetic.IntegerTape
open RKResearch.Certified.Arithmetic.Quartic
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem preserve_comp {α β γ : Type*} {o : Ops α} {p : Ops β} {q : Ops γ}
    {f : α→β} {g : β→γ} (h : Preserves o p f) (j : Preserves p q g) :
    Preserves o q (g∘f) := by
  refine ⟨fun a b=>?_,fun a b=>?_,fun a b=>?_,fun a=>?_⟩
  · simp only [Function.comp_apply,h.add,j.add]
  · simp only [Function.comp_apply,h.sub,j.sub]
  · simp only [Function.comp_apply,h.mul,j.mul]
  · simp only [Function.comp_apply,h.neg,j.neg]

theorem g_exact_2_value_zero {x y u : K}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y)
    (qroot : twoEndedBackQuartic x y=0)
    (h : twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 2=0) :
    value (5*y) (evaluate x ∘ gExact2)=0 := by
  have q : monicValue (5*y) (evaluate x ∘ monicTape)=0 := by
    rw [monic_tape_value,qroot,mul_zero]
  let readV (p : V Tape) := value (5*y) (evaluate x ∘ p)
  have sem : Preserves (quotientOps tapeOps monicTape) (ringOps K) readV :=
    preserve_comp (map_quotient_ops (tape_evaluation_preserves x) monicTape)
      (value_quotient_preserves q)
  have same : evaluate x ∘ gExact2=evaluate x ∘ gComputed2 := by
    funext i
    simp only [Function.comp_apply]
    have e : trim (gComputed2 i)=gExact2 i := congrFun g_exact_2 i
    rw [←e,evaluate_trim]
  rw [same]
  change readV (gComputed2)=0
  have eq : readV (gComputed2)=det3 (ringOps K)
        (readV ∘ ![momentTape0,momentTape1,momentTape2])
        (readV ∘ ![momentTape1,momentTape2,momentTape3])
        (readV ∘ ![momentTape2,momentTape3,momentTape4]) :=
    map_det3 sem _ _ _
  rw [eq]
  have c : det3 (ringOps K)
        (readV ∘ ![momentTape0,momentTape1,momentTape2])
        (readV ∘ ![momentTape1,momentTape2,momentTape3])
        (readV ∘ ![momentTape2,momentTape3,momentTape4])=
      ((4950000:K)*twoEndedBackSlope x y)^3*
        twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 2 := by
    change readV momentTape0*(readV momentTape2*readV momentTape4-readV momentTape3*readV momentTape3)-
      readV momentTape1*(readV momentTape1*readV momentTape4-readV momentTape3*readV momentTape2)+
      readV momentTape2*(readV momentTape1*readV momentTape3-readV momentTape2*readV momentTape2)=_
    simp only [readV,moment_tape_value_0 fit,moment_tape_value_1 fit,moment_tape_value_2 fit,moment_tape_value_3 fit,moment_tape_value_4 fit,twoEndedHankelMinor,Nat.reduceAdd]
    ring
  rw [c,h,mul_zero]

theorem g_exact_3_value_zero {x y u : K}
    (fit : twoEndedBackSlope x y*u=twoEndedBackNumerator x y)
    (qroot : twoEndedBackQuartic x y=0)
    (h : twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 3=0) :
    value (5*y) (evaluate x ∘ gExact3)=0 := by
  have q : monicValue (5*y) (evaluate x ∘ monicTape)=0 := by
    rw [monic_tape_value,qroot,mul_zero]
  let readV (p : V Tape) := value (5*y) (evaluate x ∘ p)
  have sem : Preserves (quotientOps tapeOps monicTape) (ringOps K) readV :=
    preserve_comp (map_quotient_ops (tape_evaluation_preserves x) monicTape)
      (value_quotient_preserves q)
  have same : evaluate x ∘ gExact3=evaluate x ∘ gComputed3 := by
    funext i
    simp only [Function.comp_apply]
    have e : trim (gComputed3 i)=gExact3 i := congrFun g_exact_3 i
    rw [←e,evaluate_trim]
  rw [same]
  change readV (gComputed3)=0
  have eq : readV (gComputed3)=det3 (ringOps K)
        (readV ∘ ![momentTape0,momentTape1,momentTape2])
        (readV ∘ ![momentTape1,momentTape2,momentTape3])
        (readV ∘ ![momentTape3,momentTape4,momentTape5]) :=
    map_det3 sem _ _ _
  rw [eq]
  have c : det3 (ringOps K)
        (readV ∘ ![momentTape0,momentTape1,momentTape2])
        (readV ∘ ![momentTape1,momentTape2,momentTape3])
        (readV ∘ ![momentTape3,momentTape4,momentTape5])=
      ((4950000:K)*twoEndedBackSlope x y)^3*
        twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 3 := by
    change readV momentTape0*(readV momentTape2*readV momentTape5-readV momentTape3*readV momentTape4)-
      readV momentTape1*(readV momentTape1*readV momentTape5-readV momentTape3*readV momentTape3)+
      readV momentTape2*(readV momentTape1*readV momentTape4-readV momentTape2*readV momentTape3)=_
    simp only [readV,moment_tape_value_0 fit,moment_tape_value_1 fit,moment_tape_value_2 fit,moment_tape_value_3 fit,moment_tape_value_4 fit,moment_tape_value_5 fit,twoEndedHankelMinor,Nat.reduceAdd]
    ring
  rw [c,h,mul_zero]

#print axioms g_exact_2_value_zero
#print axioms g_exact_3_value_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
