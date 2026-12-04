module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningGoodSection
public import RKCert.ReviewedNative.SDIRK8OriginalValuationClockPolynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial GradedPathHeight ShiftedWords

variable {K : Type*} [Field K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The frame already contains the full path, so a second path hypothesis
is not needed. -/
private theorem walks (F : Frame A b g) : ∃j,Steps (edgeMatrix A g) b 9 j :=
  ⟨F.spine.node 0,F.spine.node 1,F.spine.edge 0,F.spine.node 2,F.spine.edge 1,
    F.spine.node 3,F.spine.edge 2,F.spine.node 4,F.spine.edge 3,
    F.spine.node 5,F.spine.edge 4,F.spine.node 6,F.spine.edge 5,
    F.spine.node 7,F.spine.edge 6,F.spine.node 8,F.spine.edge 7,
    F.spine.node 9,F.spine.edge 8,F.spine.terminal⟩

variable [CharZero K]

theorem original_projection_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (same : F.u/g=F.t/g) :
    NativePencilProjection.zEval g equalOpeningProjection=0 := by
  have hs:=original_valuation_clock o F.width.le lo ng hd (walks F) F
  have hn:=Legendre.FullFourth.original_norm F o lo ng hd dirty
  rw [same] at hs hn
  exact projection_zero_of_joint g (F.t/g) hs hn

/-- A single finite set for the entire chart over any one characteristic-zero
field, not a finite set depending on a proposed tableau. -/
noncomputable def equalOpeningDiagonals (K : Type*) [Field K] : Finset K := by
  classical
  exact (equalOpeningProjection.map (Int.castRingHom K)).roots.toFinset

private theorem equalOpeningProjection_map_ne_zero (L : Type*) [Field L] [CharZero L] :
    equalOpeningProjection.map (Int.castRingHom L) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom L) from
    Int.cast_injective)).2 equalOpeningProjection_ne_zero

theorem root_mem_and_algebraic (g : K)
    (h : NativePencilProjection.zEval g equalOpeningProjection=0) :
    g∈equalOpeningDiagonals K ∧ IsAlgebraic ℚ g := by
  classical
  constructor
  · change g∈(equalOpeningProjection.map (Int.castRingHom K)).roots.toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (equalOpeningProjection_map_ne_zero K),Polynomial.IsRoot,Polynomial.eval_map]
    exact h
  · refine ⟨equalOpeningProjection.map (Int.castRingHom ℚ),equalOpeningProjection_map_ne_zero ℚ,?_⟩
    rw [Polynomial.aeval_def,Polynomial.eval₂_map,show (algebraMap ℚ K).comp (Int.castRingHom ℚ)=
      Int.castRingHom K from Subsingleton.elim _ _]
    exact h

theorem original_finite_diagonals (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (same : F.u/g=F.t/g) :
    g∈equalOpeningDiagonals K ∧ IsAlgebraic ℚ g :=
  root_mem_and_algebraic g (original_projection_zero F o lo ng hd dirty same)

/-- On a ten-stage chain the equal-opening condition simply says that the
second and ninth abscissae sum to one (indices 1 and 8 in Lean). -/
theorem equal_clock_pair_finite {A : Matrix (Fin 10) (Fin 10) K} {b : Fin 10→K}
    (o : HasOrder 8 A b) (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (walk : ∃j,Steps (edgeMatrix A g) b 9 j)
    (equal : nodes A 1+nodes A 8=1) :
    g∈equalOpeningDiagonals K ∧ IsAlgebraic ℚ g := by
  obtain ⟨F⟩:=physical_frame (le_refl 10) lo g hd walk
  have stage (i : Fin 10) : F.spine.node i=i := Fin.ext (F.index i)
  apply original_finite_diagonals F o lo ng hd dirty
  apply congrArg (fun x : K=>x/g)
  simp only [Frame.u,Frame.t,RearRead.rearShift,stage]
  linear_combination -equal

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
