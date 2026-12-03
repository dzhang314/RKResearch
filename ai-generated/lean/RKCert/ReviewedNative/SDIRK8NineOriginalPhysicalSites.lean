module

public import RKCert.ReviewedNative.SDIRK8NineClock1D3Physical
public import RKCert.ReviewedNative.SDIRK8NineClock1D12Physical
public import RKCert.ReviewedNative.SDIRK8NineClock2D3Physical
public import RKCert.ReviewedNative.SDIRK8NineClock2D12Physical
public import RKCert.ReviewedNative.SDIRK8NineOriginalFullFibers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A lost original head has exactly one repeated clock. Its nine remaining
abscissae are the ordered specializations of one of four complete fibers.
Neither an individual weight nor the true eighth-moment discrepancy is
cancelled. The result does not assert existence on any fiber. -/
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber
open ThreeClocks OrientedPencil IntegerPolyRootReplay QuadraticPackedRead
variable {K : Type*} [Field K] [CharZero K]

def ClockModel (P : ZP) (L : Law) (Y : Form) (w : Fin 9→Form) (c : Fin 10→K) (g y : K) : Prop :=
  ∃z : K,Section P L Y g y z ∧ c ∘ (4:Fin 10).succAbove=fun i=>val (w i) g z

def OriginalSites (c : Fin 10→K) (g t u : K) : Prop := ∃y : K,g*y=u ∧ (
  (t=g ∧ c 4=2*g ∧ (ClockModel pencilThree1 Frame1D3.law Frame1D3.yr Frame1D3.sites c g y ∨
    ClockModel pencilTwelve1 Frame1D12.law Frame1D12.yr Frame1D12.sites c g y)) ∨
  (t=2*g ∧ c 4=g ∧ (ClockModel pencilThree2 Frame2D3.law Frame2D3.yr Frame2D3.sites c g y ∨
    ClockModel pencilTwelve2 Frame2D12.law Frame2D12.yr Frame2D12.sites c g y)))

structure PhysicalSites (c : Fin 10→K) (g t u : K) : Prop where
  model : OriginalSites c g t u
  injective : Function.Injective (c ∘ (4:Fin 10).succAbove)
  repeated : c 4=c 0 ∨ c 4=c 1

omit [CharZero K] in
private theorem original_repeat {c : Fin 10→K} {g t u : K} (shape : LostTen c g t u) : c 4=c 0 ∨ c 4=c 1 := by
  rcases shape.phase with p|p
  · right
    have e : c 1=g+t:=congrFun shape.coordinates 1
    rw [p.2,e,p.1]
    ring
  · left
    exact p.2.trans (congrFun shape.coordinates 0).symm

theorem sites_of_opening {c : Fin 10→K} {g t u : K} (ng : g≠0) (shape : LostTen c g t u)
    (paid : Complete g t u) : PhysicalSites c g t u := by
  obtain ⟨y,hy,⟨sh,q⟩|⟨sh,q⟩⟩:=paid
  · have opening : g*1=t:=(mul_one g).trans sh.symm
    have current : LostTen c g (g*1) (g*y):=by rw [opening,hy];exact shape
    have rep : c 4=2*g:=by
      rcases shape.phase with e|e
      · exact e.2
      · exact (ng (by linear_combination sh-e.1)).elim
    have v : c 4=(3-(1:K))*g:=by rw [rep];ring
    rcases q with ⟨z,p⟩|⟨z,p⟩
    · have coord:=Frame1D3.clock_model p current v
      refine ⟨⟨y,hy,Or.inl ⟨sh,rep,Or.inl ⟨z,p,coord⟩⟩⟩,?_,original_repeat shape⟩
      rw [coord]
      exact Frame1D3.all_distinct p
    · have coord:=Frame1D12.clock_model p current v
      refine ⟨⟨y,hy,Or.inl ⟨sh,rep,Or.inr ⟨z,p,coord⟩⟩⟩,?_,original_repeat shape⟩
      rw [coord]
      exact Frame1D12.all_distinct p
  · have opening : g*2=t:=(mul_comm g 2).trans sh.symm
    have current : LostTen c g (g*2) (g*y):=by rw [opening,hy];exact shape
    have rep : c 4=g:=by
      rcases shape.phase with e|e
      · exact (ng (by linear_combination e.1-sh)).elim
      · exact e.2
    have v : c 4=(3-(2:K))*g:=by rw [rep];ring
    rcases q with ⟨z,p⟩|⟨z,p⟩
    · have coord:=Frame2D3.clock_model p current v
      refine ⟨⟨y,hy,Or.inr ⟨sh,rep,Or.inl ⟨z,p,coord⟩⟩⟩,?_,original_repeat shape⟩
      rw [coord]
      exact Frame2D3.all_distinct p
    · have coord:=Frame2D12.clock_model p current v
      refine ⟨⟨y,hy,Or.inr ⟨sh,rep,Or.inr ⟨z,p,coord⟩⟩⟩,?_,original_repeat shape⟩
      rw [coord]
      exact Frame2D12.all_distinct p

end RKResearch.Certified.Graded.DepthNine.ClosedFiber

namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords ClosedFiber
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_lost_head_physical_sites (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → PhysicalSites (nodes A ∘ F.spine.node) g F.t F.u) ∧
      (F.rearHead (F.spine.node 6)=0 → PhysicalSites ((1-nodes A) ∘ F.rearSites) g F.u F.t) := by
  obtain ⟨F,h,forward,back⟩:=original_full_opening_fibers o w lo ng hd walk
  exact ⟨F,h,fun lost=>sites_of_opening ng (F.lost_front_ten o lo ng hd h lost) (forward lost),
    fun lost=>sites_of_opening ng (F.lost_rear_ten o lo ng hd h lost) (back lost)⟩

end RKResearch.Certified.Graded.DepthNine.Frame
