module

import RKCert.ReviewedNative.SubspaceRankDebit
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RKResearch.Certified.RankDebitAudit

open Matrix Module RankDebit

-- These are exactly the three physical images in the five-Gauss outsider
-- cut. This checks the coordinate algebra, not their paid RK inclusions.
example {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (S : Set ι) (M : Matrix ι ι K) (g p : ι → K)
    (E F : Submodule K (ι → K))
    (hGE : E.map (diagonal g).toLin' ≤ E.map M.toLin')
    (hPF : F.map (diagonal p).toLin' ≤ E.map M.toLin')
    (hPzero : ∀ i ∈ S, p i = 0) :
    finrank K (F.map (diagonal p).toLin') +
      finrank K ((E.map (diagonal g).toLin').map
        (LinearMap.funLeft K K (Subtype.val : S → ι))) ≤
      finrank K (E.map M.toLin') := by
  refine finrank_add_finrank_map_le_of_le_ker _ hGE hPF ?_
  rintro _ ⟨x, _, rfl⟩
  rw [LinearMap.mem_ker]
  funext i
  change ((diagonal p).toLin' x) i.val = (0 : K)
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, hPzero i.val i.property, zero_mul]

#print axioms finrank_add_finrank_map_le_of_le_ker

end RKResearch.Certified.RankDebitAudit
