module

public import RKCert.ReviewedNative.SDIRK8OrderedMiddleClocks
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Original fifth-coordinate scalar relation: the strict two-site
pencil factors as one actual middle edge, not merely a zero determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.FifthTap
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words ShiftedWords
open ShiftedProbes CubicReads FrontRead RearRead DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem strict_entry (F : Frame A b g) (o : HasOrder 8 A b) (e r : Leg K)
    (pay : e.cost+1+r.cost≤7) (ce : F.cover.Col 4 (col A g F.t e))
    (rr : F.cover.Row 5 (rowLeg A b g F.u r)) :
    value g F.t F.u [.hop g] e r =
      rowLeg A b g F.u r (F.spine.node 5)*
        (edgeMatrix A g (F.spine.node 5) (F.spine.node 4)*col A g F.t e (F.spine.node 4)):=by
  have ep:=actual_value o g F.t F.u [.hop g] e r pay
  change rowLeg A b g F.u r ⬝ᵥ act A (.hop g) (col A g F.t e)=_ at ep
  rw [act_hop,fw,pow_one] at ep
  exact ep.symm.trans (by simpa only [pow_one] using F.cover.two_cut (n:=1) rfl (F.alone 4) (F.alone 5) rr ce)

omit [CharZero K] in
theorem front_regular (F : Frame A b g) (e : F.Ends) (j : Bool) :
    F.cover.Col 4 (col A g F.t (regular g (nodes A (F.spine.node 3)) j)) := by
  cases j with
  | false=>
    change F.cover.Col 4 (act A (.hop g) F.frontHead)
    rw [act_hop]
    exact F.cover.col_power e.front 1
  | true=>
    change F.cover.Col 4 (act A (.mark (nodes A (F.spine.node 3))) F.frontHead)
    apply next_col (k:=3) e.front
    intro i t f
    exact congrArg (nodes A) ((F.alone 3).2.2 i t f)

omit [CharZero K] in
theorem rear_regular (F : Frame A b g) (e : F.Ends) (i : Bool) :
    F.cover.Row 5 (rowLeg A b g F.u (regular g (nodes A (F.spine.node 6)) i)) := by
  cases i with
  | false=>
    change F.cover.Row 5 (adjAct A (.hop g) F.rearHead)
    rw [adj_hop,←row_one_is_step]
    exact F.cover.row_power (c:=5) (n:=1) e.rear
  | true=>
    let d:=nodes A (F.spine.node 6)
    change F.cover.Row 5 (adjAct A (.mark d) F.rearHead)
    have eq : adjAct A (.mark d) F.rearHead=codiag (nodes A) d F.rearHead:=by
      funext k
      change nodes A k*F.rearHead k-d*F.rearHead k=F.rearHead k*(nodes A k-d)
      ring
    rw [eq]
    apply F.cover.mark_row (a:=5) e.rear
    intro k alive level
    exact sub_eq_zero.mpr (congrArg (nodes A) ((F.alone 6).2.2 k alive level))

/-- Derivative and marked head values are not divided. -/
theorem front_physical (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    let e:=regular g (nodes A (F.spine.node 3))
    let r:=rearVertical g F.u
    let T:=table g F.t F.u e r [.hop g]
    T false false*((nodes A (F.spine.node 4)-nodes A (F.spine.node 3))*F.frontHead (F.spine.node 4)) =
      T false true*FrontRead.hop A g F.frontHead (F.spine.node 4) := by
  let e:=regular g (nodes A (F.spine.node 3))
  let r:=rearVertical g F.u
  have e0:=strict_entry F o (e false) (r false) (by change 3+1+3≤7;decide) (front_regular F h false) (rear_regular F h false)
  have e1:=strict_entry F o (e true) (r false) (by change 3+1+3≤7;decide) (front_regular F h true) (rear_regular F h false)
  change value g F.t F.u [.hop g] (e false) (r false)*_=value g F.t F.u [.hop g] (e true) (r false)*_
  rw [e0,e1]
  change _*(_*act A (.hop g) F.frontHead _)*_=_*(_*act A (.mark _) F.frontHead _)*_
  rw [act_hop,act_mark]
  rw [show fw (edgeMatrix A g) 1 F.frontHead=FrontRead.hop A g F.frontHead by
    simp [fw,FrontRead.hop]]
  change _*(_*FrontRead.hop A g F.frontHead _)*_=_*(_*((nodes A _-nodes A _)*F.frontHead _))*_
  ring


/-- The local signed clock is the complement of the original clock;
the relation here is written first in the original ordinary coordinate. -/
theorem rear_physical (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    let e:=frontVertical g F.t
    let r:=regular g (nodes A (F.spine.node 6))
    let T:=table g F.t F.u e r [.hop g]
    T false false*((nodes A (F.spine.node 5)-nodes A (F.spine.node 6))*F.rearHead (F.spine.node 5)) =
      T true false*reverseStep A g F.rearHead (F.spine.node 5) := by
  let e:=frontVertical g F.t
  let r:=regular g (nodes A (F.spine.node 6))
  have z0:=strict_entry F o (e false) (r false) (by change 3+1+3≤7;decide) (front_regular F h false) (rear_regular F h false)
  have z1:=strict_entry F o (e false) (r true) (by change 3+1+3≤7;decide) (front_regular F h false) (rear_regular F h true)
  change value g F.t F.u [.hop g] (e false) (r false)*_=value g F.t F.u [.hop g] (e false) (r true)*_
  rw [z0,z1]
  change adjAct A (.hop g) F.rearHead _*(_*_)*_=adjAct A (.mark _) F.rearHead _*(_*_)*_
  rw [adj_hop]
  change reverseStep A g F.rearHead _*(_*_)*_=
    (nodes A _*F.rearHead _-nodes A _*F.rearHead _)*(_*_)*_
  ring

end RKResearch.Certified.Graded.DepthNine.Hybrid.FifthTap
