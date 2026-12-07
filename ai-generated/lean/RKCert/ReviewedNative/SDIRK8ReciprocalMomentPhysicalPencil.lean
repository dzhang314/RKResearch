module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRegularRead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentTwoSite
public import RKCert.ReviewedNative.SDIRK8NineActiveChainFrame
import RKCert.ReviewedNative.GradedAdjacentSingletonPencil
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal reciprocal moment pencil is realized by the two
original supported middle sites. Its common trace factor and one
extra strict reciprocal factor are carried by the site vectors and
edge, so subsequent arbitrary common rebases preserve the clocks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words
open ShiftedWords ShiftedProbes DepthEight.Accelerated
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def actualLeft (F : Frame A b g) (j : Bool) :=
  act A (markCode g (regularOption (nodes A (F.spine.node 3)) j)) F.frontHead

def actualRight (F : Frame A b g) : Bool→Fin s→K
  | false=>F.rearHead ᵥ* edgeMatrix A g
  | true=>codiag (nodes A) (nodes A (F.spine.node 6)) F.rearHead

def actualRegularTrace (F : Frame A b g) (i j : Bool) (m : Central) :=
  trace g F.t F.u ((regularWord (nodes A (F.spine.node 3))
    (nodes A (F.spine.node 6)) i j m).map (markCode g))

omit [CharZero K] in
theorem actualLeft_support (F : Frame A b g) (h : F.Ends) (j : Bool) :
    F.cover.Col 4 (actualLeft F j) := by
  cases j with
  | false=>
    change F.cover.Col 4 (act A (.hop g) F.frontHead)
    rw [act_hop]
    exact F.cover.col_power h.front 1
  | true=>
    change F.cover.Col 4 (act A (.mark (nodes A (F.spine.node 3))) F.frontHead)
    apply next_col (k:=3) h.front
    intro i active level
    exact congrArg (nodes A) ((F.alone 3).2.2 i active level)

omit [CharZero K] in
theorem actualRight_support (F : Frame A b g) (h : F.Ends) (i : Bool) :
    F.cover.Row 5 (actualRight F i) := by
  cases i with
  | false=>
    simpa only [actualRight,pow_one] using F.cover.row_power (c:=5) (n:=1) h.rear
  | true=>
    change F.cover.Row 5 (codiag (nodes A) (nodes A (F.spine.node 6)) F.rearHead)
    apply F.cover.mark_row (a:=5) h.rear
    intro k active level
    exact sub_eq_zero.mpr (congrArg (nodes A) ((F.alone 6).2.2 k active level))

omit [CharZero K] in
private theorem regular_run_middle (F : Frame A b g) (i j : Bool) (m : Central) :
    run A ((regularWord (nodes A (F.spine.node 3))
      (nodes A (F.spine.node 6)) i j m).map (markCode g)) F.frontHead=
      act A (markCode g (regularOption (nodes A (F.spine.node 6)) i))
        (run A ((centralWord (R:=K) m).map (markCode g)) (actualLeft F j)) := by
  cases m <;> rfl

omit [CharZero K] in
private theorem regular_right_move (F : Frame A b g) (i : Bool) (z : Fin s→K) :
    F.rearHead ⬝ᵥ act A (markCode g (regularOption (nodes A (F.spine.node 6)) i)) z=
      actualRight F i ⬝ᵥ z := by
  cases i with
  | false=>
    change F.rearHead ⬝ᵥ act A (.hop g) z=
      (F.rearHead ᵥ* edgeMatrix A g) ⬝ᵥ z
    rw [act_hop,fw,pow_one]
    exact Matrix.dotProduct_mulVec _ _ _
  | true=>
    change F.rearHead ⬝ᵥ act A (.mark (nodes A (F.spine.node 6))) z=
      codiag (nodes A) (nodes A (F.spine.node 6)) F.rearHead ⬝ᵥ z
    rw [act_mark]
    exact move_diag _ _ _ _

theorem regular_actual_read (F : Frame A b g) (o : HasOrder 8 A b)
    (i j : Bool) (m : Central) :
    actualRight F i ⬝ᵥ run A ((centralWord (R:=K) m).map (markCode g))
      (actualLeft F j)=actualRegularTrace F i j m := by
  have len : ((regularWord (nodes A (F.spine.node 3))
      (nodes A (F.spine.node 6)) i j m).map (markCode g)).length≤3 := by
    simpa only [List.length_map] using
      regular_word_budget (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6)) i j m
  have paid:=trace_true o g F.t F.u
    ((regularWord (nodes A (F.spine.node 3)) (nodes A (F.spine.node 6)) i j m).map (markCode g)) len
  change F.rearHead ⬝ᵥ run A ((regularWord (nodes A (F.spine.node 3))
      (nodes A (F.spine.node 6)) i j m).map (markCode g)) F.frontHead=
      actualRegularTrace F i j m at paid
  rw [regular_run_middle F i j m,regular_right_move F i] at paid
  exact paid

theorem regular_trace_mass_sites (F : Frame A b g) (o : HasOrder 8 A b)
    (h : F.Ends) (i j : Bool) :
    actualRegularTrace F i j .mass=
      actualRight F i (F.spine.node 4)*actualLeft F j (F.spine.node 4)+
      actualRight F i (F.spine.node 5)*actualLeft F j (F.spine.node 5) := by
  have e:=regular_actual_read F o i j .mass
  change actualRight F i ⬝ᵥ actualLeft F j=actualRegularTrace F i j .mass at e
  exact e.symm.trans (F.cover.adjacent_dot (F.alone 4) (F.alone 5)
    (actualRight_support F h i) (actualLeft_support F h j))

theorem regular_trace_clock_sites (F : Frame A b g) (o : HasOrder 8 A b)
    (h : F.Ends) (i j : Bool) :
    actualRegularTrace F i j .clock=
      actualRight F i (F.spine.node 4)*
        (nodes A (F.spine.node 4)*actualLeft F j (F.spine.node 4))+
      actualRight F i (F.spine.node 5)*
        (nodes A (F.spine.node 5)*actualLeft F j (F.spine.node 5)) := by
  have ec : F.cover.Col 4 (actualLeft F j):=actualLeft_support F h j
  have rc : F.cover.Row 5 (actualRight F i):=actualRight_support F h i
  have cc : F.cover.Col 4 (fun k=>nodes A k*actualLeft F j k) := by
    intro k hk nz
    exact ec k hk (fun z=>nz (by change nodes A k * actualLeft F j k = 0; rw [z,mul_zero]))
  have e:=regular_actual_read F o i j .clock
  change actualRight F i ⬝ᵥ act A (.mark 0) (actualLeft F j)=
    actualRegularTrace F i j .clock at e
  rw [act_mark] at e
  have eq : Words.diag (nodes A) 0 (actualLeft F j)=
      (fun k=>nodes A k*actualLeft F j k) := by
    funext k
    exact congrArg (fun z=>z*actualLeft F j k) (sub_zero _)
  rw [eq] at e
  exact e.symm.trans (F.cover.adjacent_dot (F.alone 4) (F.alone 5) rc cc)

theorem regular_trace_strict_sites (F : Frame A b g) (o : HasOrder 8 A b)
    (h : F.Ends) (i j : Bool) :
    actualRegularTrace F i j .strict=
      actualRight F i (F.spine.node 5)*
        (edgeMatrix A g (F.spine.node 5) (F.spine.node 4)*
          actualLeft F j (F.spine.node 4)) := by
  have e:=regular_actual_read F o i j .strict
  change actualRight F i ⬝ᵥ act A (.hop g) (actualLeft F j)=
    actualRegularTrace F i j .strict at e
  rw [act_hop,fw,pow_one] at e
  exact e.symm.trans (by simpa only [pow_one] using
    (F.cover.two_cut (n:=1) rfl (F.alone 4) (F.alone 5)
      (actualRight_support F h i) (actualLeft_support F h j)))

def leftFoot (F : Frame A b g) (x : K) (j : Bool) : SitePair K :=
  ⟨outerScale x j*actualLeft F j (F.spine.node 4),
    outerScale x j*actualLeft F j (F.spine.node 5)⟩

def rightFoot (F : Frame A b g) (x : K) (i : Bool) : SitePair K :=
  ⟨commonScale x*outerScale x i*actualRight F i (F.spine.node 4),
    commonScale x*outerScale x i*actualRight F i (F.spine.node 5)⟩

def physicalEdge (F : Frame A b g) (x : K) :=
  x*edgeMatrix A g (F.spine.node 5) (F.spine.node 4)

theorem actual_regular_entry (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends)
    (x u v : K) (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u) (i j : Bool) :
    PaidEntry x (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (physicalEdge F x)
      (regularLeft x u (nodes A (F.spine.node 3)) j)
      (regularRight x v (nodes A (F.spine.node 6)) i)
      (leftFoot F x j) (rightFoot F x i) := by
  let a:=nodes A (F.spine.node 3)
  let d:=nodes A (F.spine.node 6)
  have m : (readPair (regularLeft x u a j) (regularRight x v d i)).m=
      commonScale x*outerScale x i*outerScale x j*actualRegularTrace F i j .mass := by
    simpa only [centralValue,centralScale,mul_one,ht,hv,actualRegularTrace] using
      regular_read_scaled g x u v a d hx i j .mass
  have c : (readPair (regularLeft x u a j) (regularRight x v d i)).c=
      commonScale x*outerScale x i*outerScale x j*actualRegularTrace F i j .clock := by
    simpa only [centralValue,centralScale,mul_one,ht,hv,actualRegularTrace] using
      regular_read_scaled g x u v a d hx i j .clock
  have t : strictSlot x (readPair (regularLeft x u a j) (regularRight x v d i))=
      commonScale x*outerScale x i*outerScale x j*x*actualRegularTrace F i j .strict := by
    simpa only [centralValue,centralScale,ht,hv,actualRegularTrace] using
      regular_read_scaled g x u v a d hx i j .strict
  constructor
  · change (readPair (regularLeft x u a j) (regularRight x v d i)).m=_
    rw [m,regular_trace_mass_sites F o h i j]
    unfold leftFoot rightFoot
    ring
  · change (readPair (regularLeft x u a j) (regularRight x v d i)).c=_
    rw [c,regular_trace_clock_sites F o h i j]
    unfold leftFoot rightFoot
    ring
  · change strictSlot x (readPair (regularLeft x u a j) (regularRight x v d i))=_
    rw [t,regular_trace_strict_sites F o h i j]
    unfold leftFoot rightFoot physicalEdge
    ring

/-- This is the original regular pair before the reflected shifts or
chart-dependent common head scalings. -/
theorem actual_regular_moment_pencil (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends)
    (x u v : K) (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u) :
    PaidPencil x (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (physicalEdge F x)
      (regularLeft x u (nodes A (F.spine.node 3)) false)
      (regularLeft x u (nodes A (F.spine.node 3)) true)
      (regularRight x v (nodes A (F.spine.node 6)) false)
      (regularRight x v (nodes A (F.spine.node 6)) true)
      (leftFoot F x false) (leftFoot F x true)
      (rightFoot F x false) (rightFoot F x true) :=
  ⟨actual_regular_entry F o h x u v hx ht hv false false,
    actual_regular_entry F o h x u v hx ht hv false true,
    actual_regular_entry F o h x u v hx ht hv true false,
    actual_regular_entry F o h x u v hx ht hv true true⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
