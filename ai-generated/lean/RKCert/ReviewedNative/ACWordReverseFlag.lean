module

public import RKCert.ReviewedNative.ACWordColumns
public import RKCert.ReviewedNative.ACWordReflectedMoments
public import RKCert.ReviewedNative.ReverseFlag

import Lean.Elab.Tactic.Omega

public section

/-! # The existing physical reverse flag on the paid A,C word filtration -/
namespace RKResearch.Certified.Graded.Reverse

open RKResearch

variable {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem reflectedStageRow_acWord_annih (h : HasACWordOrder p A b)
    (j k : ℕ) (pay : j+k+2≤p) : reflectedStageRow A b k ∈ annih (acWordSpace A j) := by
  have cut : acWordSpace A j ≤ (row (reflectedStageRow A b k)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,hj,rfl⟩
    exact h.reflectedStageRow_Φ ht k (by omega)
  exact mem_annih.mpr (fun v hv => cut hv)

/-- Word order alone pays the exact same column/row cutoff for the
unchanged all-monomial reverse flag. -/
theorem primitiveBack_acWord_annih (h : HasACWordOrder p A b) (j n : ℕ)
    (pay : j+n+2≤p) : primitiveBack A b n ≤ annih (acWordSpace A j) := by
  refine adjointFlag_annih_of_graded_columns (p:=p) (acWordSpace A) (mat_acWordSpace A)
    (one_sub_diag_acWordSpace A) (fun j hj => reflectedStageRow_acWord_annih h j 0 (by omega))
    (monomialCredit A b) ?_ j n pay
  intro l m hm
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact reflectedStageRow_acWord_annih h l k.val (by have := k.isLt; omega)

end RKResearch.Certified.Graded.Reverse
