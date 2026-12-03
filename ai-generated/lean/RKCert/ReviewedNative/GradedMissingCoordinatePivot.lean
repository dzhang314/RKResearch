module

public import RKCert.ReviewedNative.GradedCoordinatePivots
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! A nonzero vector invisible on the first n+1 coordinates prevents
any new pivot after n already-separated ones in an (n+1)-dimensional
space. The missing coordinate is not assumed to be a graph level. -/
namespace RKResearch.Certified.Graded
open Module
variable {I K : Type*} [Fintype I] [Field K]

theorem missing_coordinate_pivot {n : ℕ} (U : Submodule K (I→K))
    (s : Fin (n+1)→I) (v : Fin n→I→K) (cap : finrank K U≤n+1)
    (ins : ∀j,v j∈U) (diag : ∀ j,v j (s j.castSucc)≠0)
    (tri : ∀ (i j : Fin n),i<j → v j (s i.castSucc)=0)
    {f w : I→K} (fm : f∈U) (off : ∀ j:Fin n,f (s j.castSucc)=0)
    (wm : w∈U) (live : w≠0) (skip : ∀j,w (s j)=0) : f (s (Fin.last n))=0 := by
  by_contra born
  let V : Fin (n+1)→I→K:=Fin.snoc v f
  apply live
  apply zero_from_coordinate_pivots U s V cap _ _ _ wm skip
  · exact Fin.lastCases (by simpa only [V,Fin.snoc_last] using fm)
      (fun j=>by simpa only [V,Fin.snoc_castSucc] using ins j)
  · exact Fin.lastCases (by simpa only [V,Fin.snoc_last] using born)
      (fun j=>by simpa only [V,Fin.snoc_castSucc] using diag j)
  · intro i j
    induction i using Fin.lastCases with
    | last=>intro lt0;exact (not_lt_of_ge (Fin.le_last j) lt0).elim
    | cast i=>
      induction j using Fin.lastCases with
      | last=>intro _;simpa only [V,Fin.snoc_last] using off i
      | cast j=>intro lt0;simpa only [V,Fin.snoc_castSucc] using tri i j lt0

end RKResearch.Certified.Graded
