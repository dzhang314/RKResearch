module

public import RKCert.ReviewedNative.SDIRK8NineActiveChainFrame
public import RKCert.ReviewedNative.GradedMarkedHeadPencils

@[expose] public section

/-! Original scalar coupling on the third consecutive overlap, and the
actual two-site pencil when either head is delayed. Nothing in these
statements assumes that the head or a middle output weight is nonzero. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight CubicPencil GradedPathHeight.Words ShiftedWords ShiftedProbes DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def three (g : K) : List (Letter K) := [.hop g,.hop g,.hop g]

def frontPencil (F : Frame A b g) :=
  Profile.pencil3 (fun i j=>rows (edgeMatrix A g) (fun t=>1-nodes A t) b
    (F.spine.node 8) (F.spine.node 7) i ⬝ᵥ after (edgeMatrix A g) (nodes A) F.frontHead j)
def rearPencil (F : Frame A b g) :=
  Profile.pencil3 (fun i j=>before (edgeMatrix A g) (fun t=>1-nodes A t) F.rearHead i ⬝ᵥ
    cols (edgeMatrix A g) (nodes A) 1 (F.spine.node 1) (F.spine.node 2) j)

variable [CharZero K]

theorem true_three_read (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    trace g F.t F.u (three g)=F.rearHead (F.spine.node 6)*
      (edgeMatrix A g (F.spine.node 6) (F.spine.node 5)*
      (edgeMatrix A g (F.spine.node 5) (F.spine.node 4)*
      (edgeMatrix A g (F.spine.node 4) (F.spine.node 3)*F.frontHead (F.spine.node 3)))) := by
  let N:=edgeMatrix A g
  let v:=F.frontHead
  have x1 : F.cover.Col 4 (N *ᵥ v):=by simpa only [pow_one] using F.cover.col_power h.front 1
  have x2 : F.cover.Col 5 (N *ᵥ (N *ᵥ v)):=by simpa only [pow_one] using F.cover.col_power x1 1
  have x3 : F.cover.Col 6 (N *ᵥ (N *ᵥ (N *ᵥ v))):=by simpa only [pow_one] using F.cover.col_power x2 1
  have run3 : run A (three g) v=N *ᵥ (N *ᵥ (N *ᵥ v)):=by
    change act A (.hop g) (act A (.hop g) (act A (.hop g) v))=_
    simp only [act_hop,fw,pow_one,N]
  rw [←trace_true o _ _ _ _ (show (three g).length≤3 by change 3≤3;decide)]
  change F.rearHead ⬝ᵥ run A (three g) v=_
  rw [run3,F.cover.singleton_dot (F.alone 6) h.rear x3,
    F.cover.next_site_read (F.alone 5) (F.alone 6).1 (F.alone 6).2.1 x2,
    F.cover.next_site_read (F.alone 4) (F.alone 5).1 (F.alone 5).2.1 x1,
    F.cover.next_site_read (F.alone 3) (F.alone 4).1 (F.alone 4).2.1 h.front]

theorem coupling_zero_iff (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends) :
    trace g F.t F.u (three g)=0 ↔ F.rearHead (F.spine.node 6)=0 ∨ F.frontHead (F.spine.node 3)=0 := by
  have a : edgeMatrix A g (F.spine.node 6) (F.spine.node 5)≠0:=F.spine.edge 5
  have c : edgeMatrix A g (F.spine.node 5) (F.spine.node 4)≠0:=F.spine.edge 4
  have d : edgeMatrix A g (F.spine.node 4) (F.spine.node 3)≠0:=F.spine.edge 3
  rw [F.true_three_read o h]
  simp only [mul_eq_zero,a,c,d,false_or]

theorem delayed_front (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends)
    (lost : F.frontHead (F.spine.node 3)=0) :
    trace g F.t F.u (three g)=0 ∧ F.frontPencil=0 := by
  have ext : F.cover.Col 4 F.frontHead:=by
    intro i ai nz
    have lo:=h.front i ai nz
    by_contra! bad
    have eq:=((F.alone 3).2.2 i ai (by change F.cover.level i=3;omega))
    exact nz ((congrArg F.frontHead eq).trans lost)
  exact ⟨(F.coupling_zero_iff o h).2 (Or.inr lost),front_pencil (k:=4) F.cover
    (F.alone 5) (F.alone 6) (F.alone 8) (F.alone 7) _ _ _ _ ext F.cover.true_row⟩

theorem delayed_rear (F : Frame A b g) (o : HasOrder 8 A b) (h : F.Ends)
    (lost : F.rearHead (F.spine.node 6)=0) :
    trace g F.t F.u (three g)=0 ∧ F.rearPencil=0 := by
  have ext : F.cover.Row 5 F.rearHead:=by
    intro i nz
    obtain ⟨ai,up⟩:=h.rear i nz
    refine ⟨ai,?_⟩
    by_contra! bad
    have eq:=((F.alone 6).2.2 i ai (by change F.cover.level i=6;omega))
    exact nz ((congrArg F.rearHead eq).trans lost)
  exact ⟨(F.coupling_zero_iff o h).2 (Or.inl lost),rear_pencil (k:=0) F.cover
    (F.alone 1) (F.alone 2) (F.alone 3) (F.alone 4) _ _ _ _ ext (F.cover.all_col _)⟩

theorem original_delayed_pencils (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (trace g F.t F.u (three g)=0 ↔ F.rearHead (F.spine.node 6)=0 ∨ F.frontHead (F.spine.node 3)=0) ∧
      (F.frontHead (F.spine.node 3)=0 → trace g F.t F.u (three g)=0 ∧ F.frontPencil=0) ∧
      (F.rearHead (F.spine.node 6)=0 → trace g F.t F.u (three g)=0 ∧ F.rearPencil=0) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  exact ⟨F,h,F.coupling_zero_iff o h,F.delayed_front o h,F.delayed_rear o h⟩

end RKResearch.Certified.Graded.DepthNine.Frame
