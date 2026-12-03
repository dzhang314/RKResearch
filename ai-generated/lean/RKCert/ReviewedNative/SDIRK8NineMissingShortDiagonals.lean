module

public import RKCert.ReviewedNative.SDIRK8ShortPencilFactor1
public import RKCert.ReviewedNative.SDIRK8ShortPencilFactor2
public import RKCert.ReviewedNative.SDIRK8NineMissingShiftRatios

@[expose] public section

/-! Four small original diagonal factors contain every possible loss
of either genuine head on a full chain. No claim that one such loss
occurs on those factors or that an arbitrary nine-edge chain fails. -/
namespace RKResearch.Certified.Graded.OrientedPencil
open DepthEight.ShortFace IntegerPolyRootReplay
variable {K : Type*} [Field K] [CharZero K]

def PhaseOne (g : K) := eval pencilThree1 g=0 ∨ eval pencilTwelve1 g=0
def PhaseTwo (g : K) := eval pencilThree2 g=0 ∨ eval pencilTwelve2 g=0
def PhaseCover (g t : K) := (t=g ∧ PhaseOne g) ∨ (t=2*g ∧ PhaseTwo g)

theorem scalar_phase_cover {g t u : K} (ng : g≠0) (phase : t=g ∨ t=2*g)
    (m : rawM g t u=0) (l : shortL g t u=0) : PhaseCover g t := by
  let y:=u/g
  have e : g*y=u:=mul_div_cancel₀ _ ng
  rcases phase with a|a
  · refine Or.inl ⟨a,original_four1 g y ng ?_ ?_⟩
    · rw [show g*1=t from (mul_one g).trans a.symm,e]
      exact m
    · rw [show g*1=t from (mul_one g).trans a.symm,e]
      exact l
  · refine Or.inr ⟨a,original_four2 g y ng ?_ ?_⟩
    · rw [show g*2=t from (mul_comm _ _).trans a.symm,e]
      exact m
    · rw [show g*2=t from (mul_comm _ _).trans a.symm,e]
      exact l

end RKResearch.Certified.Graded.OrientedPencil

namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords OrientedPencil DepthEight.ShortFace
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_missing_cover (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → PhaseCover g F.t) ∧
      (F.rearHead (F.spine.node 6)=0 → PhaseCover g F.u) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  refine ⟨F,h,?_,?_⟩
  · intro lost
    obtain ⟨m,l⟩:=F.delayed_front o h lost
    exact scalar_phase_cover ng (F.front_missing_shift o lo ng hd h lost) m ((F.front_pencil_eval o h).symm.trans l)
  · intro lost
    obtain ⟨m,l⟩:=F.delayed_rear o h lost
    exact scalar_phase_cover ng (F.rear_missing_shift o lo ng hd h lost) ((flip_m g F.t F.u).trans m)
      ((F.rear_pencil_eval o h).symm.trans l)

theorem both_live_outside (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j)
    (avoid : ¬(PhaseOne g ∨ PhaseTwo g)) :
    ∃ F : Frame A b g,F.Ends ∧ F.frontHead (F.spine.node 3)≠0 ∧ F.rearHead (F.spine.node 6)≠0 ∧
      rawM g F.t F.u≠0 := by
  obtain ⟨F,h,front,rear⟩:=original_missing_cover o w lo ng hd walk
  have no (t : K) : ¬PhaseCover g t:=fun v=>avoid (v.elim (fun p=>Or.inl p.2) (fun p=>Or.inr p.2))
  have hi : F.frontHead (F.spine.node 3)≠0:=fun z=>no _ (front z)
  have ri : F.rearHead (F.spine.node 6)≠0:=fun z=>no _ (rear z)
  exact ⟨F,h,hi,ri,fun z=>((F.coupling_zero_iff o h).mp z).elim ri hi⟩

end RKResearch.Certified.Graded.DepthNine.Frame
