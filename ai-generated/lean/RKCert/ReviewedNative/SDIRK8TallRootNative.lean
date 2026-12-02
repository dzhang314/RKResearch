module

public import RKCert.ReviewedNative.SDIRK8ShiftedScalarCalibration
public import RKCert.ReviewedNative.GradedPathHeightSixCover
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! From ordinary order eight to an actual eight-edge path at a root
of the seventh shifted tall scalar. No separate graph-depth, support,
numerical-abscissa, individual-weight or noncancellation assumptions. -/
namespace RKResearch.Certified.Graded.ShiftedWords
open RKResearch GradedPathHeight GradedPathHeight.Words
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]

section Path
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I K} {b : I→K}

theorem eight_at_tall_root (h : HasOrder 8 A b) (width : Fintype.card I≤10) (g : K) (hL : L g=0) :
    ∃ j,Steps (edgeMatrix A g) b 8 j := by
  have six : b ⬝ᵥ fw (edgeMatrix A g) 6 1≠0 := by
    intro z
    rw [true_tall h g (by decide)] at z
    exact L_disjoint_M g hL (by simpa only [z,mul_zero] using (mod_tall6 g).symm)
  have seven : b ⬝ᵥ fw (edgeMatrix A g) 7 1=0 := by
    rw [true_tall h g (by decide)]
    exact (mul_eq_zero.mp ((mod_tall7 g).trans hL)).resolve_left (by norm_num)
  apply eight_steps_of_marked (nodes A) (alpha g) width six seven
  · intro r hr z hz
    rw [true_single h g hr] at hz
    exact mod_one_cal g hL hr z hz
  · intro r t r0 rt tu
    rw [true_double h g rt (by omega)]
    exact mod_two_cal g hL r0 rt tu

/-- A seven-edge walk exists unconditionally at width ten; this replays
the depth floor using only the present short order and scalar chain. -/
theorem seven_always (h : HasOrder 8 A b) (width : Fintype.card I≤10) (g : K) :
    ∃ j,Steps (edgeMatrix A g) b 7 j := by
  by_cases z : L g=0
  · obtain ⟨_,i,_,e⟩ := eight_at_tall_root h width g z
    exact ⟨i,e⟩
  · apply has_steps_of_paid
    rw [true_tall h g (by decide)]
    exact fun h0=>z (by simpa only [h0,mul_zero] using (mod_tall7 g).symm)

end Path

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- Strictly chronological edges of the original matrix, with actual
terminal output. -/
def ChronPath (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) : ℕ → Fin s → Prop
  | 0,j => b j≠0
  | n+1,j => ∃ i,j < i ∧ A i j≠0 ∧ ChronPath A b n i

omit [CharZero K] in
private theorem chronological (g : K) (ht : A.IsLowerTriangular) (hd : ∀ i,A i i=g) :
    ∀ n j,Steps (edgeMatrix A g) b n j → ChronPath A b n j := by
  intro n
  induction n with
  | zero => exact fun _ z=>z
  | succ n ih =>
    intro j witness
    obtain ⟨i,tap,tail⟩ := witness
    have diff : i≠j := by
      intro eq
      subst j
      exact tap (by simp [edgeMatrix,hd])
    have trueTap : A i j≠0 := by simpa [edgeMatrix,diff] using tap
    have increasing : j < i := by
      by_contra! f
      exact trueTap (ht (show i < j from lt_of_le_of_ne f diff))
    exact ⟨i,increasing,trueTap,ih _ tail⟩

theorem HasOrder.eight_strict_edges_at_tall_root (h : HasOrder 8 A b) (width : s≤10)
    (g : K) (ht : A.IsLowerTriangular) (hd : ∀ i,A i i=g) (hL : L g=0) :
    ∃ j,ChronPath A b 8 j := by
  obtain ⟨j,w⟩ := eight_at_tall_root h (by simpa only [Fintype.card_fin] using width) g hL
  exact ⟨j,chronological g ht hd 8 j w⟩

theorem HasOrder.seven_strict_edges_always (h : HasOrder 8 A b) (width : s≤10)
    (g : K) (ht : A.IsLowerTriangular) (hd : ∀ i,A i i=g) : ∃ j,ChronPath A b 7 j := by
  obtain ⟨j,w⟩ := seven_always h (by simpa only [Fintype.card_fin] using width) g
  exact ⟨j,chronological g ht hd 7 j w⟩

end RKResearch.Certified.Graded.ShiftedWords
