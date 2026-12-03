module

public import RKCert.ReviewedNative.SDIRK8NineFit1D3Calibrated
public import RKCert.ReviewedNative.SDIRK8NineFit1D12Calibrated
public import RKCert.ReviewedNative.SDIRK8NineFit2D3Calibrated
public import RKCert.ReviewedNative.SDIRK8NineFit2D12Calibrated
public import RKCert.ReviewedNative.SDIRK8NineOriginalPhysicalSites
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The actual nine pooled masses and nine pooled weighted marks, on either
legitimate orientation, specialize from explicit affine vectors. Their
parameter is the actual eighth-moment residual. Three centered identities
survive even if an original row or a pooled site has zero weight. -/
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber
open IntegerPolyRootReplay QuadraticPackedRead OrientedPencil MarkedQuadrature MarkedQuadrature.NineFit OriginalMarkFit
variable {K : Type*} [Field K] [CharZero K]

def readVec (v : Fin 9→Form) (g z : K) : Fin 9→K := fun i=>val (v i) g z

structure Recorded (a : Fin 9) (c e w h u d m n : Fin 9→K) : Prop where
  mass : w=affine u d (moment w c 8-(1:K)/9)
  mark : h=affine m n (moment w c 8-(1:K)/9)
  centered : ∀k≤2,squareTerms late a c e (affine u d (moment w c 8-(1:K)/9))
    (affine m n (moment w c 8-(1:K)/9)) k=0

def FittedFiber (P : ZP) (L : Law) (Y : Form) (s u d m n : Fin 9→Form) (a : Fin 9) (c e w h : Fin 9→K)
    (g y : K) : Prop := ∃z : K,Section P L Y g y z ∧ c=readVec s g z ∧
      Recorded a c e w h (readVec u g z) (readVec d g z) (readVec m g z) (readVec n g z)

theorem record_fit {P : ZP} {L : Law} {Y : Form} {s u d m n : Fin 9→Form} {a : Fin 9}
    {c e w h v : Fin 9→K} {g y z : K} (p : Section P L Y g y z) (coord : c=readVec s g z)
    (apart : Function.Injective c) (original : SquareInput a c e w h v)
    (cal : Calibration a (readVec s g z) e (readVec u g z) (readVec d g z) (readVec m g z) (readVec n g z)) :
    FittedFiber P L Y s u d m n a c e w h g y := by
  rw [←coord] at cal
  obtain ⟨W,H⟩:=original_affine original.pay cal apart original.marked
  obtain ⟨t,ht,sq⟩:=two_original_squares original.pay cal apart original.marked original.squared original.singleton
  refine ⟨z,p,coord,W,H,?_⟩
  rw [ht] at sq
  exact sq

def OriginalFit (a : Fin 9) (b c q : Fin 10→K) (g t u : K) : Prop :=
  let C:=c ∘ (4:Fin 10).succAbove
  let W:=mergeCoefficient 4 a b
  let H:=mergeCoefficient 4 a (b*q)
  let E:=earlyFactor g t
  ∃y : K,g*y=u ∧ (
    (t=g ∧ a=1 ∧ (FittedFiber pencilThree1 Frame1D3.law Frame1D3.yr Frame1D3.sites
      Frame1D3.wZero Frame1D3.wSlope Frame1D3.hZero Frame1D3.hSlope a C E W H g y ∨
      FittedFiber pencilTwelve1 Frame1D12.law Frame1D12.yr Frame1D12.sites
      Frame1D12.wZero Frame1D12.wSlope Frame1D12.hZero Frame1D12.hSlope a C E W H g y)) ∨
    (t=2*g ∧ a=0 ∧ (FittedFiber pencilThree2 Frame2D3.law Frame2D3.yr Frame2D3.sites
      Frame2D3.wZero Frame2D3.wSlope Frame2D3.hZero Frame2D3.hSlope a C E W H g y ∨
      FittedFiber pencilTwelve2 Frame2D12.law Frame2D12.yr Frame2D12.sites
      Frame2D12.wZero Frame2D12.wSlope Frame2D12.hZero Frame2D12.hSlope a C E W H g y)))

theorem original_fitted {a : Fin 9} {b c q : Fin 10→K} {g t u : K}
    (ng : g≠0) (shape : PhysicalSites c g t u) (phase : RepeatPhase g t a) (pay : PoolAt a b c q)
    (heads : opening b q g t) : OriginalFit a b c q g t u := by
  obtain ⟨y,hy,⟨sh,_,cases⟩|⟨sh,_,cases⟩⟩:=shape.model
  · have site : a=1:=by
      rcases phase with e|e
      · exact e.2
      · exact (ng (by linear_combination sh-e.1)).elim
    subst a
    have same : g*1=t:=(mul_one g).trans sh.symm
    have orig:=pool_reads heads (by decide : (1:Fin 9)∉late) pay
    refine ⟨y,hy,Or.inl ⟨sh,rfl,?_⟩⟩
    rcases cases with ⟨z,p,C⟩|⟨z,p,C⟩
    · exact Or.inl (record_fit p C shape.injective orig (same ▸ Frame1D3.original_calibration p))
    · exact Or.inr (record_fit p C shape.injective orig (same ▸ Frame1D12.original_calibration p))
  · have site : a=0:=by
      rcases phase with e|e
      · exact (ng (by linear_combination e.1-sh)).elim
      · exact e.2
    subst a
    have same : g*2=t:=(mul_comm g 2).trans sh.symm
    have orig:=pool_reads heads (by decide : (0:Fin 9)∉late) pay
    refine ⟨y,hy,Or.inr ⟨sh,rfl,?_⟩⟩
    rcases cases with ⟨z,p,C⟩|⟨z,p,C⟩
    · exact Or.inl (record_fit p C shape.injective orig (same ▸ Frame2D3.original_calibration p))
    · exact Or.inr (record_fit p C shape.injective orig (same ▸ Frame2D12.original_calibration p))

end RKResearch.Certified.Graded.DepthNine.ClosedFiber

namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords ClosedFiber OriginalMarkFit RearRead CubicReads
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_pooled_affine_fibers (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      (F.frontHead (F.spine.node 3)=0 → ∃a : Fin 9,OriginalFit a (b ∘ F.spine.node)
        (nodes A ∘ F.spine.node) (D2 A ∘ F.spine.node) g F.t F.u) ∧
      (F.rearHead (F.spine.node 6)=0 → b*D2 A≠0 → ∃(q : Fin s→K)(a : Fin 9),b*q=signedSecond A b ∧
        OriginalFit a (b ∘ F.rearSites) ((1-nodes A) ∘ F.rearSites) (q ∘ F.rearSites) g F.u F.t) := by
  obtain ⟨F,h,fwd,rev⟩:=original_lost_head_physical_sites o w lo ng hd walk
  refine ⟨F,h,?_,?_⟩
  · intro lost
    obtain ⟨a,phase,reads,paid⟩:=F.front_pooled_marks o lo ng hd h lost
    exact ⟨a,original_fitted ng (fwd lost) phase paid (original_forward reads)⟩
  · intro lost seen
    obtain ⟨q,a,eq,phase,reads,paid⟩:=F.rear_pooled_marks o lo ng hd h lost seen
    exact ⟨q,a,eq,original_fitted ng (rev lost) phase paid (original_signed reads)⟩

end RKResearch.Certified.Graded.DepthNine.Frame
