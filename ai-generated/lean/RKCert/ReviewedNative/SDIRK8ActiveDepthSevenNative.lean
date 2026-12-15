module

public import RKCert.ReviewedNative.SDIRK8LevelMarksNonzero
public import RKCert.ReviewedNative.SDIRK8ActiveReachCover
public import Mathlib.LinearAlgebra.Matrix.Block
import RKCert.ReviewedNative.GradedPathHeightSingletonCensus

@[expose] public section

/-! End-to-end active strict path for order eight and at most ten stages. -/
namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {g : K}

namespace LevelCover
variable (D : LevelCover A b g)

include D in
/-- Seven levels are insufficient at width ten, even with arbitrary inactive observations:
all seven levels are occupied; at least two interior ones are singletons. -/
theorem eleven_of_cover (ho : HasOrder 8 A b) : 11≤s := by
  by_contra! sm
  let E : GradedPathHeight.Profile (edge A g) b 6 :=
    ⟨D.active,D.level,D.bound,D.weight,D.raises⟩
  obtain ⟨r,t,ir,it,hr,hrt,ht,Rr,T⟩ := E.two_of_seven_levels
    (by rw [Fintype.card_fin]; omega) (D.level_occupied ho)
  have calib {k : ℕ} (up : k≤6) {i : Fin s} (a : E.Alone k i) :
      ∀ j,D.active j → D.level j=k → 6*nodes A j=asix g k := by
    have clock_eq (j : Fin s) (hj : D.active j) (hl : D.level j=k) : nodes A j=nodes A i :=
      congrArg (nodes A) (a.2.2 j hj hl)
    have clock_value := D.scalar_of_constant ho up (nodes A i) clock_eq
    intro j hj hl
    rw [clock_eq j hj hl,clock_value]
  exact pair_ne_zero ho (D.L_zero ho) hr hrt ht
    (D.pair_zero hrt (by omega) (calib (by omega) Rr) (calib (by omega) T))

end LevelCover

/-- Seven actual edges in `A-gI` reach an individually nonzero output.
For a common physical diagonal this is a claim about strict edges; on a general
matrix a diagonal edge of `A-gI` need not vanish. -/
theorem actual_reaches_seven (ho : HasOrder 8 A b) (hs : s≤10) (g : K) :
    ∃ j, Reaches A b g 7 j := by
  by_contra e
  let D := coverOfNoSeven (A:=A) (b:=b) (g:=g) (fun j hj => e ⟨j,hj⟩)
  have v := D.eleven_of_cover ho
  omega

/-- Strict chronology, spelled out without the scalar residual graph. -/
def Chronological (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) : ℕ → Fin s → Prop
  | 0,j => b j ≠ 0
  | k+1,j => ∃ i, j < i ∧ A i j ≠ 0 ∧ Chronological A b k i

theorem reaches_chronological (ht : A.IsLowerTriangular) (hd : ∀ i, A i i=g) (k : ℕ)
    (j : Fin s) (hj : Reaches A b g k j) : Chronological A b k j := by
  induction k generalizing j with
  | zero => exact hj
  | succ k ih =>
    obtain ⟨i,hi,h⟩ := hj
    have ne : i≠j := by
      intro eq
      subst j
      simp [edge,hd] at hi
    have aij : A i j≠0 := by simpa [edge,ne] using hi
    have ji : j < i := by
      by_contra! le
      exact aij (ht (show i < j from lt_of_le_of_ne le ne))
    exact ⟨i,ji,aij,ih i h⟩

/-- End-to-end native order-eight width/depth theorem, over any char-zero field. -/
theorem HasOrder.seven_strict_edges {g : K} (ho : HasOrder 8 A b) (hs : s≤10)
    (ht : A.IsLowerTriangular) (hd : ∀ i, A i i=g) : ∃ j, Chronological A b 7 j := by
  obtain ⟨j,h⟩ := actual_reaches_seven ho hs g
  exact ⟨j,reaches_chronological ht hd 7 j h⟩

end RKResearch.Certified.Graded.SDIRKEightDepth
