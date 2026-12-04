module

public import RKCert.ReviewedNative.SDIRK8DetectedSquareDeterminants
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalSilent
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Apply the five-coordinate obstruction to the original four grade-two
inputs, with the actual stage-order defect in the fifth column. This is
the necessity half only: no computed nonzero determinant is asserted. -/
namespace RKResearch.Certified.Graded.FiveCoordinate
open FiniteRootedTree FrontRead RearRead CubicReads GradedPathHeight ShiftedWords
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def forwardInputs (A : Matrix (Fin s) (Fin s) K) (g : K) : Fin 4→Fin s→K :=
  ![1,nodes A,(nodes A)^2,hop A g (hop A g 1)]

def reverseInputs (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g : K) : Fin 4→Fin s→K :=
  ![b,reverseMark A 0 b,reverseMark A 0 (reverseMark A 0 b),reverseStep A g (reverseStep A g b)]

omit [CharZero K] in
theorem forward_paid (A : Matrix (Fin s) (Fin s) K) (g : K) (k : Fin 4) :
    forwardInputs A g k∈treeSpace A 2:=by
  have w : (1:Fin s→K)∈treeSpace A 0:=by
    simpa using (Φ_mem_treeSpace A .leaf (j:=0) (by decide))
  have n : nodes A∈treeSpace A 1:=mat_treeSpace A 0 w
  fin_cases k
  · exact treeSpace_mono A (by decide : 0≤2) w
  · exact treeSpace_mono A (by decide : 1≤2) n
  · change (nodes A)^2∈_
    rw [pow_two]
    exact diag_treeSpace A 1 n
  · exact hop_tree g (hop_tree g w)

theorem reverse_paid (o : HasOrder 8 A b) (g : K) (k : Fin 4) :
    cleanTest A 5 (reverseInputs A b g k):=by
  have w : cleanTest A 7 b:=clean_seed o (by decide)
  fin_cases k
  · exact cleanTest_mono (by decide : 5≤7) w
  · exact clean_mark 0 (cleanTest_mono (by decide : 6≤7) w)
  · exact clean_mark 0 (clean_mark 0 w)
  · exact clean_step g (clean_step g w)

theorem actual_square_laws (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : DepthNine.Frame A b g,F.Ends ∧
      (∀site : Fin 5→Fin s, (sample site 1 (appendColumn (fun k=>volterra A (forwardInputs A g k)) ((D2 A)^2))).det=0) ∧
      ((F.t=g ∨ F.t=2*g) → ∀site : Fin 5→Fin s,(signedMatrix A b site (reverseInputs A b g)).det=0):=by
  obtain ⟨F,e,live⟩:=DepthNine.Hybrid.PaidSextic.Silent.front_vertical_detected o w lo ng hd walk
  refine ⟨F,e,fun site=>ordinary_square o w lo (fun i=>(hd i).trans_ne ng) site 1
    (forwardInputs A g) (forward_paid A g),?_⟩
  intro side site
  exact detected_square o w lo ng hd
    (top_sink F.cover (cover_full o w lo ng hd F.cover) (F.alone 9).2.1)
    (live side).2 site (reverseInputs A b g) (reverse_paid o g)

end RKResearch.Certified.Graded.FiveCoordinate
