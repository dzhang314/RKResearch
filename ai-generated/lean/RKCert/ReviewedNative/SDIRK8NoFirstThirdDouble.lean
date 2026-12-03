module

public import RKCert.ReviewedNative.SDIRK8ThirdHeightMean
public import RKCert.ReviewedNative.SDIRK8NoSingletonFirst

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords GradedPathHeight GradedPathHeight.Profile FrontRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- The second distinct-clock doubleton cannot be at height three.
The surviving locations here are two, four, five and six; neither
realizability nor an unrestricted depth-eight bound is asserted. -/
theorem first_split_other_four (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ j,A j j=g) (short : ∀ j,¬Steps (edgeMatrix A g) b 8 j) :
    ∃ k : ℕ,(k=2 ∨ k=4 ∨ k=5 ∨ k=6) ∧ (forwardProfile short).SplitClock (nodes A) 1 ∧
      (forwardProfile short).SplitClock (nodes A) k ∧
      ∀ r,r<8 → (forwardProfile short).census r=occupants 1 k r := by
  let D:=forwardProfile short
  obtain ⟨e,pos,first,other,count⟩:=first_height_split o width low g nz hd short
  have ne : e.val+1≠3:=by
    intro bad
    rw [bad] at count other
    obtain ⟨z,src⟩:=D.one_census (show D.census 0=1 by rw [count 0 (by decide)];decide)
    obtain ⟨k,mid⟩:=D.one_census (show D.census 2=1 by rw [count 2 (by decide)];decide)
    obtain ⟨u,v,pair,sep⟩:=pair_from_split (D:=D) (show D.census 1=2 by rw [count 1 (by decide)];decide) first
    obtain ⟨i,j,ai,li,aj,lj,dif⟩:=other
    have ei:=third_clock_mean o width low g nz hd short src pair sep mid ai li
    have ej:=third_clock_mean o width low g nz hd short src pair sep mid aj lj
    apply dif
    linear_combination (ei-ej)/2
  have bound:=e.isLt
  exact ⟨e.val+1,by omega,first,other,count⟩

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
