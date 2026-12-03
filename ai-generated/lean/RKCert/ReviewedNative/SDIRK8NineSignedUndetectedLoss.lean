module

public import RKCert.ReviewedNative.SDIRK8SignedSevenExit1
public import RKCert.ReviewedNative.SDIRK8SignedSevenExit2
public import RKCert.ReviewedNative.SDIRK8NineOrdinaryUndetectedLoss

@[expose] public section

/-! A missing signed accelerated head detects the original pointwise ordinary
quadratic defect. If that defect is undetected then both original heads, and
their three-edge coupling, are nonzero. The undetected hypothesis is not a
consequence of order. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords CubicReads OrientedPencil DepthEight.ShortFace DepthEight.Accelerated SignedNodal
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem missing_rear_detects_quadratic (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    b*D2 A≠0 := by
  intro zero
  let y:=F.t/g
  let c:=(1-nodes A) ∘ F.rearSites
  have ey : g*y=F.t:=mul_div_cancel₀ _ ng
  have shape:=F.lost_rear_ten o lo ng hd h lost
  change ThreeClocks.LostTen c g F.u F.t at shape
  have nod:=F.rear_undetected_nodal o lo ng hd h lost zero
  change beta g F.t*read7 g F.u F.t (c 4) (c 5)=0 at nod
  obtain ⟨m,l⟩:=F.delayed_rear o h lost
  have mass:=(flip_m g F.t F.u).trans m
  have pencil:=(F.rear_pencil_eval o h).symm.trans l
  rcases shape.phase with ⟨t,a⟩|⟨t,a⟩
  · have sh : g*1=F.u:=(mul_one g).trans t.symm
    have mm : rawM g (g*1) (g*y)=0:=by rw [sh,ey];exact mass
    have ll : shortL g (g*1) (g*y)=0:=by rw [sh,ey];exact pencil
    apply impossible1 g y (c 5) ng mm (original_four1 g y ng mm ll)
    · rw [sh,ey]
      exact shape.middle
    · rw [sh,ey]
      simpa only [a] using nod
  · have sh : g*2=F.u:=(mul_comm _ _).trans t.symm
    have mm : rawM g (g*2) (g*y)=0:=by rw [sh,ey];exact mass
    have ll : shortL g (g*2) (g*y)=0:=by rw [sh,ey];exact pencil
    apply impossible2 g y (c 5) ng mm (original_four2 g y ng mm ll)
    · rw [sh,ey]
      exact shape.middle
    · rw [sh,ey]
      simpa only [a] using nod

theorem original_undetected_heads_live (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) (silent : b*D2 A=0) :
    ∃ F : Frame A b g,F.Ends ∧ F.frontHead (F.spine.node 3)≠0 ∧ F.rearHead (F.spine.node 6)≠0 ∧
      trace g F.t F.u (three g)≠0 := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  have early : F.frontHead (F.spine.node 3)≠0:=fun lost=>F.missing_front_detects_quadratic o lo ng hd h lost silent
  have late : F.rearHead (F.spine.node 6)≠0:=fun lost=>F.missing_rear_detects_quadratic o lo ng hd h lost silent
  exact ⟨F,h,early,late,fun zero=>((F.coupling_zero_iff o h).mp zero).elim late early⟩

end RKResearch.Certified.Graded.DepthNine.Frame
