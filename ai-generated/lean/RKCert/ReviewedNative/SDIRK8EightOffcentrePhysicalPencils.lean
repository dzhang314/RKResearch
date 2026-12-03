module

public import RKCert.ReviewedNative.GradedMarkedHeadPencils
public import RKCert.ReviewedNative.SDIRK8AcceleratedSpineEnds

@[expose] public section

/-! The actual J and L rank pencils on either attainable off-centre
cover at depth eight. The rear clock is reflected; the starting row on
that side is the literal output b, including any zero components. -/
namespace RKResearch.Certified.Graded.DepthEight.Frame
open GradedPathHeight CubicPencil ShiftedWords Accelerated
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def frontCubic (F : Frame A b g) :=
  cols (edgeMatrix A g) (nodes A) 1 (F.spine.node 1) (F.spine.node 2)
def rearCubic (F : Frame A b g) :=
  rows (edgeMatrix A g) (fun i=>1-nodes A i) b (F.spine.node 7) (F.spine.node 6)
def commonJ (F : Frame A b g) :=
  Profile.pencil3 (fun r c=>F.rearCubic r ⬝ᵥ ((edgeMatrix A g) *ᵥ F.frontCubic c))
def frontL (F : Frame A b g) :=
  Profile.pencil3 (fun r c=>F.rearCubic r ⬝ᵥ
    after (edgeMatrix A g) (nodes A) (high A g F.leftShift) c)
def rearL (F : Frame A b g) :=
  Profile.pencil3 (fun r c=>before (edgeMatrix A g) (fun i=>1-nodes A i)
    (low A b g F.rightShift) r ⬝ᵥ F.frontCubic c)

variable [CharZero K]

theorem pencils_at_three (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (left : F.incoming≤3) (right : 3+F.outgoing≤8) :
    F.commonJ=0 ∧ F.frontL=0 := by
  obtain ⟨D,k,e,_,_,_,rest⟩:=F.interior_layout o lo ng hd 3 left right
  have eq : k=(3:Fin 9):=Fin.ext e
  subst k
  have ctl:=F.end_controls o lo ng hd (m:=3) (by decide) (by decide) D rest
  have S : ∀t,D.Col 3 (F.frontCubic t):=
    cols_start (a:=0) D _ _ (D.all_col _) (rest 1 (by decide)) (rest 2 (by decide))
  have T : ∀t,D.Row 5 (F.rearCubic t):=
    rows_end (a:=5) D _ _ D.true_row (rest 7 (by decide)) (rest 6 (by decide))
  constructor
  · apply D.adjacent_pencil (k:=4) (rest 4 (by decide)) (rest 5 (by decide)) _ _ T
    intro t
    simpa only [pow_one] using D.col_power (S t) 1
  · exact front_pencil (k:=3) D (rest 4 (by decide)) (rest 5 (by decide))
      (rest 7 (by decide)) (rest 6 (by decide)) _ _ _ _ ctl.front D.true_row

theorem pencils_at_five (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (left : F.incoming≤5) (right : 5+F.outgoing≤8) :
    F.commonJ=0 ∧ F.rearL=0 := by
  obtain ⟨D,k,e,_,_,_,rest⟩:=F.interior_layout o lo ng hd 5 left right
  have eq : k=(5:Fin 9):=Fin.ext e
  subst k
  have ctl:=F.end_controls o lo ng hd (m:=5) (by decide) (by decide) D rest
  have S : ∀t,D.Col 3 (F.frontCubic t):=
    cols_start (a:=0) D _ _ (D.all_col _) (rest 1 (by decide)) (rest 2 (by decide))
  have T : ∀t,D.Row 5 (F.rearCubic t):=
    rows_end (a:=5) D _ _ D.true_row (rest 7 (by decide)) (rest 6 (by decide))
  constructor
  · unfold commonJ
    simp only [Matrix.dotProduct_mulVec]
    apply D.adjacent_pencil (k:=3) (rest 3 (by decide)) (rest 4 (by decide)) _ _ _ S
    intro t
    simpa only [pow_one] using D.row_power (c:=4) (n:=1) (T t)
  · exact rear_pencil (k:=0) D (rest 1 (by decide)) (rest 2 (by decide))
      (rest 3 (by decide)) (rest 4 (by decide)) _ _ _ _ ctl.rear (D.all_col _)

/-- One original spine and both conditional physical conclusions. No
nine-edge chart or scalar projection is hidden inside the pencil. -/
theorem original_offcentre_pencils (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g,
      (F.incoming≤3 → 3+F.outgoing≤8 → F.commonJ=0 ∧ F.frontL=0) ∧
      (F.incoming≤5 → 5+F.outgoing≤8 → F.commonJ=0 ∧ F.rearL=0) := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  exact ⟨F,F.pencils_at_three o lo ng hd,F.pencils_at_five o lo ng hd⟩

end RKResearch.Certified.Graded.DepthEight.Frame
