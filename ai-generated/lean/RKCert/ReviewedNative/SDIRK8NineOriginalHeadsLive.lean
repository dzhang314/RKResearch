module

public import RKCert.ReviewedNative.SDIRK8NineQuint1D3NoFit
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12NoFit
public import RKCert.ReviewedNative.SDIRK8NineQuint2D3NoFit
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12NoFit
public import RKCert.ReviewedNative.SDIRK8NineSignedUndetectedLoss

@[expose] public section

/-! Both original accelerated heads survive on an active nine-edge chain.
No pointwise defect assumption is made. This does not rule out a chain
with both heads nonzero. -/
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber
variable {K : Type*} [Field K] [CharZero K]

theorem no_original_fit {a : Fin 9} {b c q : Fin 10→K} {g t u : K}
    (h : OriginalFit a b c q g t u) : False := by
  obtain ⟨y,_,⟨sh,site,v⟩|⟨sh,site,v⟩⟩:=h
  · subst a
    have eq : g*1=t:=(mul_one g).trans sh.symm
    rw [←eq] at v
    exact v.elim Frame1D3.fitted_false Frame1D12.fitted_false
  · subst a
    have eq : g*2=t:=(mul_comm g 2).trans sh.symm
    rw [←eq] at v
    exact v.elim Frame2D3.fitted_false Frame2D12.fitted_false

end RKResearch.Certified.Graded.DepthNine.ClosedFiber

namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords CubicReads OrientedPencil DepthEight.ShortFace DepthEight.Accelerated ClosedFiber
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_full_chain_heads_live (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧ F.frontHead (F.spine.node 3)≠0 ∧ F.rearHead (F.spine.node 6)≠0 ∧
      trace g F.t F.u (three g)≠0 := by
  obtain ⟨F,h,front,rear⟩:=original_pooled_affine_fibers o w lo ng hd walk
  have first : F.frontHead (F.spine.node 3)≠0:=by
    intro lost
    obtain ⟨_,fit⟩:=front lost
    exact no_original_fit fit
  have last : F.rearHead (F.spine.node 6)≠0:=by
    intro lost
    obtain ⟨_,_,_,fit⟩:=rear lost (F.missing_rear_detects_quadratic o lo ng hd h lost)
    exact no_original_fit fit
  exact ⟨F,h,first,last,fun zero=>((F.coupling_zero_iff o h).mp zero).elim last first⟩

end RKResearch.Certified.Graded.DepthNine.Frame
