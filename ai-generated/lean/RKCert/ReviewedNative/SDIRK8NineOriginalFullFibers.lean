module

public import RKCert.ReviewedNative.SDIRK8NineFiber1D3Carrier
public import RKCert.ReviewedNative.SDIRK8NineFiber1D12Carrier
public import RKCert.ReviewedNative.SDIRK8NineFiber2D3Carrier
public import RKCert.ReviewedNative.SDIRK8NineFiber2D12Carrier

@[expose] public section

/-! On either actual lost-head orientation the original opposite opening
specializes from one of four complete triangular presentations. There is no
choice of a real root, modular split place, or nonzero individual weight. -/
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber
open OrientedPencil DepthEight.ShortFace
variable {K : Type*} [Field K] [CharZero K]

def Complete (g t u : K) : Prop := ∃y : K,g*y=u ∧ (
  (t=g ∧ ((∃z : K,Section pencilThree1 Frame1D3.law Frame1D3.yr g y z) ∨
    (∃z : K,Section pencilTwelve1 Frame1D12.law Frame1D12.yr g y z))) ∨
  (t=2*g ∧ ((∃z : K,Section pencilThree2 Frame2D3.law Frame2D3.yr g y z) ∨
    (∃z : K,Section pencilTwelve2 Frame2D12.law Frame2D12.yr g y z))))

theorem complete_of_cubics {g t u : K} (ng : g≠0) (phase : t=g ∨ t=2*g)
    (m : rawM g t u=0) (l : shortL g t u=0) : Complete g t u := by
  let y:=u/g
  have ey : g*y=u:=mul_div_cancel₀ _ ng
  refine ⟨y,ey,?_⟩
  rcases phase with sh|sh
  · have paid : g*1=t:=(mul_one g).trans sh.symm
    have mm : rawM g (g*1) (g*y)=0:=by rw [paid,ey];exact m
    have ll : shortL g (g*1) (g*y)=0:=by rw [paid,ey];exact l
    refine Or.inl ⟨sh,?_⟩
    rcases original_four1 g y ng mm ll with q|q
    · exact Or.inl (Frame1D3.actual_section g y ng mm ll q)
    · exact Or.inr (Frame1D12.actual_section g y ng mm ll q)
  · have paid : g*2=t:=(mul_comm _ _).trans sh.symm
    have mm : rawM g (g*2) (g*y)=0:=by rw [paid,ey];exact m
    have ll : shortL g (g*2) (g*y)=0:=by rw [paid,ey];exact l
    refine Or.inr ⟨sh,?_⟩
    rcases original_four2 g y ng mm ll with q|q
    · exact Or.inl (Frame2D3.actual_section g y ng mm ll q)
    · exact Or.inr (Frame2D12.actual_section g y ng mm ll q)

end RKResearch.Certified.Graded.DepthNine.ClosedFiber

namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords OrientedPencil DepthEight.ShortFace ClosedFiber
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_full_opening_fibers (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → Complete g F.t F.u) ∧
      (F.rearHead (F.spine.node 6)=0 → Complete g F.u F.t) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  refine ⟨F,h,?_,?_⟩
  · intro lost
    obtain ⟨m,l⟩:=F.delayed_front o h lost
    exact complete_of_cubics ng (F.front_missing_shift o lo ng hd h lost) m ((F.front_pencil_eval o h).symm.trans l)
  · intro lost
    obtain ⟨m,l⟩:=F.delayed_rear o h lost
    exact complete_of_cubics ng (F.rear_missing_shift o lo ng hd h lost) ((flip_m g F.t F.u).trans m)
      ((F.rear_pencil_eval o h).symm.trans l)

end RKResearch.Certified.Graded.DepthNine.Frame
