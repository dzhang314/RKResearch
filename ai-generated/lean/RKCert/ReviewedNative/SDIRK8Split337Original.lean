module

public import RKCert.ReviewedNative.SDIRK8Split337AllFactors
public import RKCert.ReviewedNative.SDIRK8OriginalFrontClockNorm
public import RKCert.ReviewedNative.SDIRK8NineOriginalRegularClockGate
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

private theorem frame_walk (F : Frame A b g) : ∃i,Steps (edgeMatrix A g) b 9 i :=
  ⟨F.spine.node 0,F.spine.node 1,F.spine.edge 0,F.spine.node 2,F.spine.edge 1,
    F.spine.node 3,F.spine.edge 2,F.spine.node 4,F.spine.edge 3,F.spine.node 5,F.spine.edge 4,
    F.spine.node 6,F.spine.edge 5,F.spine.node 7,F.spine.edge 6,F.spine.node 8,F.spine.edge 7,
    F.spine.node 9,F.spine.edge 8,F.spine.terminal⟩

variable [CharZero K]

/-- No characteristic-zero tableau is reduced modulo 337. The hypotheses
`candidate` and `branch` are exactly the two separate chart facts not supplied by
this finite-fibre theorem. -/
theorem original_split_candidate_excluded (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0)
    (same : F.u/g=F.t/g) (candidate : ∃i,diagonalRoot i g=0) (branch : carrier g (F.t/g)=0) : False := by
  have norms := Legendre.FullFourth.original_norm F o lo ng hd dirty
  have guard := ratioGuard_ne o F.width.le lo ng hd (frame_walk F) F
  rw [same] at guard norms
  have u0 : F.t/g≠0 := by
    intro h
    apply guard
    simp [ratioGuard,h]
  have u1 : F.t/g-1≠0 := by
    intro h
    apply guard
    simp [ratioGuard,h]
  have u2 : F.t/g-2≠0 := by
    intro h
    apply guard
    simp [ratioGuard,h]
  exact split_candidate_excluded g (F.t/g) candidate branch u0 u1 u2 norms

/-- The same scoped exclusion in the physical ten coordinates. -/
theorem ten_stage_split_candidate_excluded {A : Matrix (Fin 10) (Fin 10) K} {b : Fin 10→K}
    (o : HasOrder 8 A b) (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (walk : ∃j,Steps (edgeMatrix A g) b 9 j) (dirty : ∀i,monomialStageDefect A 1 i≠0)
    (equal : nodes A 1+nodes A 8=1) (candidate : ∃i,diagonalRoot i g=0)
    (branch : carrier g ((nodes A 1-g)/g)=0) : False := by
  obtain ⟨F⟩:=physical_frame (le_refl 10) lo g hd walk
  have stage (i : Fin 10) : F.spine.node i=i := Fin.ext (F.index i)
  have same : F.u/g=F.t/g := by
    apply congrArg (fun x : K=>x/g)
    simp only [Frame.u,Frame.t,RearRead.rearShift,stage]
    linear_combination -equal
  have branch₀ : carrier g (F.t/g)=0 := by simpa only [Frame.t,stage] using branch
  exact original_split_candidate_excluded F o lo ng hd dirty same candidate branch₀

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
