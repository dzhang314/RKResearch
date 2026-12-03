module

public import RKCert.ReviewedNative.SDIRK8ShortPencilSignatures
public import RKCert.ReviewedNative.SDIRK8NineDelayedPhysicalPencils
public import RKCert.ReviewedNative.SDIRK8TwoHeadTraceReversal

@[expose] public section

/-! The two-site determinant for a lost full-chain head is a scalar
function of the true diagonal and the two actual opening shifts.
The same scalar is used on both sides, in the reversed variable order;
this uses the paid sign on each marked linear word. -/
namespace RKResearch.Certified.Graded.OrientedPencil
open GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror ShiftedProbes
open DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K]

def entry (g t u : K) (i j : Fin 3) :=
  let w:=signature g (g+u) (g+2*u) i
  sign w*oneRead g t (tail g j++reverse w)

def shortL (g t u : K) := Profile.pencil3 (entry g t u)

theorem transpose_pencil (a : Fin 3→Fin 3→K) :
    Profile.pencil3 (fun i j=>a j i)=Profile.pencil3 a := by
  unfold Profile.pencil3
  ring

end RKResearch.Certified.Graded.OrientedPencil

namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight GradedPathHeight.CubicPencil ShiftedWords ShiftedWords.Mirror ShiftedProbes
open RearRead OrientedPencil DepthEight.Accelerated DepthEight.ShortFace
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem front_pencil_eval (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    F.frontPencil=shortL g F.t F.u := by
  have e1 : 1-nodes A (F.spine.node 8)=g+F.u:=by unfold Frame.u rearShift;ring
  have e2 : 1-nodes A (F.spine.node 7)=g+2*F.u:=by
    have e:=h.rear_clock
    change 1-g-nodes A (F.spine.node 7)=2*F.u at e
    linear_combination e
  apply congrArg Profile.pencil3
  funext i j
  unfold entry
  rw [signature_row,tail_col,e1,e2]
  apply pair_front o
  have l:=tail_size g j
  rw [signature_size]
  omega

theorem rear_pencil_eval (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    F.rearPencil=shortL g F.u F.t := by
  have e1 : nodes A (F.spine.node 1)=g+F.t:=by unfold Frame.t;ring
  have e2 : nodes A (F.spine.node 2)=g+2*F.t:=by linear_combination h.front_clock
  unfold shortL
  rw [←transpose_pencil]
  apply congrArg Profile.pencil3
  funext i j
  unfold entry
  rw [tail_row,signature_col,e1,e2]
  apply pair_rear o
  have l:=tail_size g i
  rw [signature_size]
  omega

theorem original_missing_scalar_pencils (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → rawM g F.t F.u=0 ∧ shortL g F.t F.u=0) ∧
      (F.rearHead (F.spine.node 6)=0 → rawM g F.u F.t=0 ∧ shortL g F.u F.t=0) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  refine ⟨F,h,?_,?_⟩
  · intro lost
    obtain ⟨m,l⟩:=F.delayed_front o h lost
    exact ⟨m,(F.front_pencil_eval o h).symm.trans l⟩
  · intro lost
    obtain ⟨m,l⟩:=F.delayed_rear o h lost
    exact ⟨(flip_m g F.t F.u).trans m,(F.rear_pencil_eval o h).symm.trans l⟩

end RKResearch.Certified.Graded.DepthNine.Frame
