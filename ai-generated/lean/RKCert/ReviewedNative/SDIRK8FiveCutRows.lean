module

public import RKCert.ReviewedNative.GradedScheduledCovariance
public import RKCert.ReviewedNative.SDIRK8TallRootNative

@[expose] public section

/-! The five independently scheduled scalar clock incidences required in
the regular depth-seven original-field projection.  Repeated numerical
clock values on distinct heights are not excluded. -/
namespace RKResearch.Certified.Graded.ShiftedWords
open RKResearch GradedPathHeight GradedPathHeight.Decorations
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

structure FiveCuts (g : K) (a k l d : ℕ) (x y z w : K) : Prop where
  ac : covariance 7 g [(a,x)] [(l,z)]=0
  ad : covariance 7 g [(a,x)] [(d,w)]=0
  bd : covariance 7 g [(k,y)] [(d,w)]=0
  acd : covariance 7 g [(a,x)] [(l,z),(d,w)]=0
  abd : covariance 7 g [(a,x),(k,y)] [(d,w)]=0

omit [Fintype I] [DecidableEq I] [CharZero K] in
private theorem add_honest {N : Matrix I I K} {b : I→K} {h r : ℕ} {D : Profile N b h}
    {i : I} (c : I→K) (cut : D.Alone r i) {xs : List (ℕ×K)} (good : Honest D c xs) :
    Honest D c ((r,c i)::xs) := by
  intro p mem
  rcases List.mem_cons.mp mem with eq|tail
  · subst p
    exact fun j aj eq=>congrArg c (cut.2.2 j aj eq)
  · exact good p tail

theorem five_rows_at_cuts {A : Matrix I I K} {b : I→K} (ho : HasOrder 8 A b) (g : K)
    (D : Profile (edgeMatrix A g) b 7) {a k l d : ℕ} {ia ik il id : I}
    (ak : a<k) (kl : k<l) (ld : l<d)
    (A0 : D.Alone a ia) (B0 : D.Alone k ik) (C0 : D.Alone l il) (D0 : D.Alone d id) :
    FiveCuts g a k l d (nodes A ia) (nodes A ik) (nodes A il) (nodes A id) := by
  have nil : Honest D (nodes A) [] := by simp [Honest]
  have HA:=add_honest (nodes A) A0 nil
  have HB:=add_honest (nodes A) B0 nil
  have HC:=add_honest (nodes A) C0 nil
  have HD:=add_honest (nodes A) D0 nil
  have HAB:=add_honest (nodes A) A0 HB
  have HCD:=add_honest (nodes A) C0 HD
  have al : a<l := by omega
  have kd : k<d := by omega
  constructor
  · exact scheduled_covariance_zero ho g D (by decide) B0 _ _ HA HC (by simpa using ak) (by simpa using kl)
  · exact scheduled_covariance_zero ho g D (by decide) B0 _ _ HA HD (by simpa using ak) (by simpa using kd)
  · exact scheduled_covariance_zero ho g D (by decide) C0 _ _ HB HD (by simpa using kl) (by simpa using ld)
  · exact scheduled_covariance_zero ho g D (by decide) B0 _ _ HA HCD (by simpa using ak)
      (by simpa using And.intro kl kd)
  · exact scheduled_covariance_zero ho g D (by decide) C0 _ _ HAB HD
      (by simpa using And.intro al kl) (by simpa using ld)

/-- A true width-ten tableau with no eight-edge output walk supplies
four actual original clocks satisfying all five homogeneous-input
equations at distinct occupied heights, not a fit to formal sites. -/
theorem exists_five_cut_rows {A : Matrix I I K} {b : I→K} (ho : HasOrder 8 A b)
    (width : Fintype.card I≤10) (g : K) (noEight : ∀ j,¬ Steps (edgeMatrix A g) b 8 j) :
    L g≠0 ∧ ∃ (a k l d : ℕ) (ia ik il id : I),0<a ∧ a<k ∧ k<l ∧ l<d ∧ d<7 ∧
      FiveCuts g a k l d (nodes A ia) (nodes A ik) (nodes A il) (nodes A id) := by
  constructor
  · intro z
    obtain ⟨j,w⟩ := eight_at_tall_root ho width g z
    exact noEight j w
  · let D:=of_no_longer (H:=7) noEight
    obtain ⟨i,w⟩ := seven_always ho width g
    obtain ⟨a,k,l,d,ia,ik,il,id,pos,ak,kl,ld,up,A0,B0,C0,D0⟩ :=
      D.four_of_eight_levels width (D.all_occupied w)
    exact ⟨a,k,l,d,ia,ik,il,id,pos,ak,kl,ld,up,five_rows_at_cuts ho g D ak kl ld A0 B0 C0 D0⟩

end RKResearch.Certified.Graded.ShiftedWords
