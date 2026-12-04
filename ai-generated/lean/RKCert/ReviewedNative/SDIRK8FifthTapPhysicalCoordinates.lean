module

public import RKCert.ReviewedNative.SDIRK8FifthTapElimination
public import RKCert.ReviewedNative.SDIRK8FifthTapSpectral
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Both physical interpretations of the same canonical pencil.
In particular the reverse sign of its regular mark is accounted for. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
open GradedPathHeight GradedPathHeight.MiddlePencil GradedPathHeight.Words ShiftedWords
open ShiftedProbes CubicReads RearRead FrontRead FifthTap
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def Physical (d : CellData) (g v a x head step : K) : Prop :=
  den d g v*x=num d g v ∧
    modelTable d g v 0 .hop false false*(x-a)*head=
      -(modelTable d g v a .hop true false)*step ∧ step≠0

omit [CharZero K] in
theorem untouched (d : CellData) (fixed : ∀ k j,d k false j true=[])
    (g v a : K) (k : Kind) (j : Bool) :
    modelTable d g v 0 k false j=modelTable d g v a k false j:=by
  simp [modelTable,fixed,IntegerPolyRootReplay.Packing.Bivariate.value]

theorem front_placement (F : Frame A b g) (o : HasOrder 8 A b) (ends : F.Ends)
    (d : CellData) (v : K) (fixed : ∀ k j,d k false j true=[])
    (tab : ∀ a,litCell true g F.t F.u a=modelTable d g v a)
    (cal : Calibrated F (frontVertical g F.t) (regular g (nodes A (F.spine.node 6)))) :
    Physical d g v (1-nodes A (F.spine.node 6)) (1-nodes A (F.spine.node 5))
      (F.rearHead (F.spine.node 5)) (reverseStep A g F.rearHead (F.spine.node 5)):=by
  let a:=1-nodes A (F.spine.node 6)
  let T:=table g F.t F.u (frontVertical g F.t) (regular g (nodes A (F.spine.node 6)))
  have mm (k : Kind) (i j : Bool) : modelTable d g v a k i j=40320*T (kindWord g k) i j:=by
    rw [←tab]
    cases k <;> simp [a,T,litCell,orientedTable,kindWord]
  have f:=untouched d fixed g v a
  have co (k : Kind) : colCross (modelTable d g v 0 .hop) (modelTable d g v 0 k)=
      (40320:K)^2*colCross (T [.hop g]) (T (kindWord g k)):=by
    simp only [colCross,f,mm,kindWord]
    ring
  refine ⟨?_,?_,?_⟩
  · unfold num den
    simp only [co,kindWord]
    have cr:=cal.1.column
    change colCross (T [.hop g]) (T [.mark 0])=nodes A (F.spine.node 5)*colCross (T [.hop g]) (T []) at cr
    change _*(1-nodes A (F.spine.node 5))=_-(40320:K)^2*colCross (T [.hop g]) (T [.mark 0])
    linear_combination (40320:K)^2*cr
  · change modelTable d g v 0 .hop false false*(_-a)*_ = -(modelTable d g v a .hop true false)*_
    rw [f,mm,mm]
    have e:=rear_physical F o ends
    change T [.hop g] false false*((nodes A (F.spine.node 5)-nodes A (F.spine.node 6))*_) =
      T [.hop g] true false*_ at e
    dsimp only [a,kindWord]
    linear_combination -(40320:K)*e
  · intro dead
    apply cal.2.2
    have ep:=strict_entry F o (frontVertical g F.t false) (regular g (nodes A (F.spine.node 6)) false)
      (by change 3+1+3≤7;decide) (front_regular F ends false) (rear_regular F ends false)
    change T [.hop g] false false=0
    rw [show T [.hop g] false false=_ from ep]
    change adjAct A (.hop g) F.rearHead (F.spine.node 5)*_=0
    rw [adj_hop,dead,zero_mul]

theorem rear_placement (F : Frame A b g) (o : HasOrder 8 A b) (ends : F.Ends)
    (d : CellData) (v : K) (fixed : ∀ k j,d k false j true=[])
    (tab : ∀ a,litCell false g F.t F.u a=modelTable d g v a)
    (cal : Calibrated F (regular g (nodes A (F.spine.node 3))) (rearVertical g F.u)) :
    Physical d g v (nodes A (F.spine.node 3)) (nodes A (F.spine.node 4))
      (F.frontHead (F.spine.node 4)) (FrontRead.hop A g F.frontHead (F.spine.node 4)):=by
  let a:=nodes A (F.spine.node 3)
  let T:=table g F.t F.u (regular g a) (rearVertical g F.u)
  have mm (k : Kind) (i j : Bool) : modelTable d g v a k i j=
      match k with
      | .clock=>signCell i j (40320*(T [] j i-T [.mark 0] j i))
      | k=>signCell i j (40320*T (kindWord g k) j i) :=by
    rw [←tab]
    cases k <;> rfl
  have f:=untouched d fixed g v a
  have cm : den d g v= -(40320:K)^2*rowCross (T [.hop g]) (T []):=by
    simp [den,colCross,rowCross,f,mm,signCell,kindWord]
    ring
  have cc : colCross (modelTable d g v 0 .hop) (modelTable d g v 0 .clock)=
      -(40320:K)^2*(rowCross (T [.hop g]) (T [])-rowCross (T [.hop g]) (T [.mark 0])):=by
    simp [colCross,rowCross,f,mm,signCell,kindWord]
    ring
  refine ⟨?_,?_,?_⟩
  · unfold num
    rw [cm,cc]
    have cr:=cal.1.row
    change rowCross (T [.hop g]) (T [.mark 0])=nodes A (F.spine.node 4)*rowCross (T [.hop g]) (T []) at cr
    linear_combination (40320:K)^2*cr
  · change modelTable d g v 0 .hop false false*(_-a)*_ = -(modelTable d g v a .hop true false)*_
    rw [f,mm,mm]
    have ep:=front_physical F o ends
    change T [.hop g] false false*((nodes A (F.spine.node 4)-a)*_) = T [.hop g] false true*_ at ep
    simp only [signCell,kindWord,ite_true,Bool.true_eq_false,ite_false,neg_neg]
    linear_combination (40320:K)*ep
  · intro dead
    apply cal.2.2
    have ep:=strict_entry F o (regular g a false) (rearVertical g F.u false)
      (by change 3+1+3≤7;decide) (front_regular F ends false) (rear_regular F ends false)
    change T [.hop g] false false=0
    rw [show T [.hop g] false false=_ from ep]
    change _*(_*act A (.hop g) F.frontHead (F.spine.node 4))=0
    rw [act_hop,show fw (edgeMatrix A g) 1 F.frontHead=FrontRead.hop A g F.frontHead by simp [fw,FrontRead.hop],
      dead,mul_zero,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
