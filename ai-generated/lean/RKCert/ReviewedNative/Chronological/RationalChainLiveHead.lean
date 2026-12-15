module

public import RKCert.ReviewedNative.Chronological.RationalPencilRead

public section

/-! # A nonzero guarded rational chain has a live head

The constant prefix quotient read remains injective on each primitive
kernel. Hence a zero head gives an entirely zero chain, and a suitable
head guard excludes the remaining dead heads. -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial Matrix

variable {K ι κ η : Type*} [Field K] [Fintype ι] {t : ℕ}

/-- If the guard excludes all ground-field dead heads, a nonzero
consecutive rational chain starts outside the rational dead kernel.
Visibility on the leading primitive kernel suffices. -/
theorem rational_chain_head_live [Fintype κ] [Fintype η]
    (P T D : Matrix κ ι K) (G : Matrix η ι K)
    (visible : Disjoint D.mulVecLin.ker P.mulVecLin.ker)
    (guard_visible : Disjoint (D.mulVecLin.ker ⊓ T.mulVecLin.ker : Submodule K (ι → K)) G.mulVecLin.ker)
    (r : Fin (t+1) → ι → RatFunc K)
    (primitive : ∀ i : Fin (t+1), r i ∈ rationalPencilKernel T D (i.val : K))
    (step : ∀ i : Fin t, rationalRead P (r i.succ) = rationalRead T (r i.castSucc))
    (guard : rationalRead G (r 0) = 0) (live : r ≠ 0) :
    r 0 ∉ ((rationalRead D).ker ⊓ (rationalRead T).ker : Submodule (RatFunc K) (ι → RatFunc K)) := by
  intro dead
  have hg : Disjoint (rationalRead (pencilRowStack D T)).ker (rationalRead G).ker :=
    rationalRead_disjoint_read G (pencilRowStack D T) (by rw [pencilRowStack_ker]; exact guard_visible)
  rw [rationalRead_pencilRowStack_ker] at hg
  have zero : r 0 = 0 := Submodule.disjoint_def.mp hg _ dead (LinearMap.mem_ker.mpr guard)
  apply live
  funext i
  change r i = 0
  induction i using Fin.induction with
  | zero => exact zero
  | succ i ih =>
    have hd := rationalPencil_disjoint_read P T D (i.succ.val : K) visible
    apply Submodule.disjoint_def.mp hd _ (primitive i.succ)
    apply LinearMap.mem_ker.mpr
    rw [step i,ih,map_zero]

end RKResearch.Certified.Graded.Chronological
