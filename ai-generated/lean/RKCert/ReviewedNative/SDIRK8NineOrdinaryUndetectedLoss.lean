module

public import RKCert.ReviewedNative.SDIRK8NodalExit1
public import RKCert.ReviewedNative.SDIRK8NodalExit2
public import RKCert.ReviewedNative.SDIRK8NineMissingShortDiagonals

@[expose] public section

/-! Only the conjunction of a missing original ordinary head and a
pointwise undetected ordinary quadratic defect is impossible here. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords CubicReads DepthEight.ShortFace OrientedPencil OrdinaryNodal
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem missing_front_detects_quadratic (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    b*D2 A≠0 := by
  intro zero
  obtain ⟨d,split⟩:=F.actual_front_moments o lo ng hd h lost zero
  let y:=F.u/g
  have ey : g*y=F.u:=mul_div_cancel₀ _ ng
  obtain ⟨m,l⟩:=F.delayed_front o h lost
  have scalarL:=(F.front_pencil_eval o h).symm.trans l
  rcases split with ⟨t,quadrature⟩|⟨t,quadrature⟩
  · have sh : g*1=F.t:=(mul_one g).trans t.symm
    have m₁ : rawM g (g*1) (g*y)=0:=by rw [sh,ey];exact m
    have l₁ : shortL g (g*1) (g*y)=0:=by rw [sh,ey];exact scalarL
    exact impossible_phase1 g y d ng m₁ (original_four1 g y ng m₁ l₁) (by rw [ey];exact quadrature)
  · have sh : g*2=F.t:=(mul_comm _ _).trans t.symm
    have m₂ : rawM g (g*2) (g*y)=0:=by rw [sh,ey];exact m
    have l₂ : shortL g (g*2) (g*y)=0:=by rw [sh,ey];exact scalarL
    exact impossible_phase2 g y d ng m₂ (original_four2 g y ng m₂ l₂) (by rw [ey];exact quadrature)

theorem original_undetected_front_live (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧ (F.frontHead (F.spine.node 3)=0 → b*D2 A≠0) ∧
      (b*D2 A=0 → F.frontHead (F.spine.node 3)≠0) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  have paid:=F.missing_front_detects_quadratic o lo ng hd h
  exact ⟨F,h,paid,fun silent lost=>paid lost silent⟩

end RKResearch.Certified.Graded.DepthNine.Frame
