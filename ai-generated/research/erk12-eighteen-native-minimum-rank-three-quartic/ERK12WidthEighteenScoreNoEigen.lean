module
public import ERK12WidthEighteenScoreSupportMask

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Reverse
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

/-- A nonzero zero-mean row supported on physical sites of distinct
clocks cannot be localized to a single clock. This reads the genuine
constant, not a separate normalized weight assumption. -/
theorem score_supported_zero_mean_affine
    (c : Fin s→K) (S : Finset (Fin s)) (inj : Set.InjOn c S)
    (w : Fin s→K) (support : w∈scoreSpace K S) (wn : w≠0)
    (mean : row w 1=0) (p q : K) (affine : ∀ i, (p*c i-q)*w i=0) :
    p=0 ∧ q=0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,w i≠0 := by
    by_contra! all
    apply wn
    exact funext all
  have iS : i∈S := by
    by_contra no
    exact hi (mem_score_space.mp support i no)
  have atI : p*c i=q := sub_eq_zero.mp ((mul_eq_zero.mp (affine i)).resolve_right hi)
  have zeroP : p=0 := by
    by_contra pn
    have others (j : Fin s) (ji : j≠i) : w j=0 := by
      by_contra hj
      have jS : j∈S := by
        by_contra no
        exact hj (mem_score_space.mp support j no)
      have atJ : p*c j=q := sub_eq_zero.mp ((mul_eq_zero.mp (affine j)).resolve_right hj)
      have eq : c j=c i := mul_left_cancel₀ pn (atJ.trans atI.symm)
      exact ji (inj jS iS eq)
    have total : (∑ j,w j)=0 := by simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using mean
    have single : (∑ j,w j)=w i :=
      Finset.sum_eq_single i (fun j _ ne=>others j ne) (by simp)
    exact hi (single.symm.trans total)
  rw [zeroP,zero_mul] at atI
  exact ⟨zeroP,atI.symm⟩

#print axioms score_supported_zero_mean_affine

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
