module

public import RKCert.ReviewedNative.ACWordSeparation
public import RKCert.ReviewedNative.EndpointCauchy

import RKCert.ReviewedNative.DIRKOrderSix
import Lean.Elab.Tactic.Omega

public section

/-! # Paid word-only midpoint moments, without a column-span equality -/
namespace RKResearch.Certified.Graded

open RKResearch

variable {ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {p : ℕ}

/-- Ordinary clock separation from paid word probes, without a zero row. -/
theorem coeff_separated_acWord_paid (h : HasACWordOrder p A b) {q j : ℕ}
    (momentPay : 2*q+1 ≤ p) (defectPay : q+j+1 ≤ p)
    (a : Fin (q+1) → K) (mem : coeffEval A q a ∈ acWordZeroSpace A j) : a = 0 :=
  coeff_separated_of_quadrature_probes h.hasQuadratureOrder momentPay
    (fun i => h.zeroSpace_le_probe_ker (j:=j) (k:=i.val) (by have := i.isLt; omega)) a mem

namespace Reverse

/-- The endpoint is outside the counted clock-plus-word-defect sum.
No equality with the complete word span is needed. -/
theorem endpoint_coordinate_out_acWord_zero_row (h : HasACWordOrder p A b) {q : ℕ}
    (pay : 2*q+1 ≤ p) {o t : ι} (hr : ∀ i, A o i = 0)
    (live : b t ≠ 0) (atOne : nodes A t = 1) :
    coordinate (K:=K) t ∉ (coeffEval A q).range ⊔ acWordZeroSpace A q := by
  have c0 : nodes A o = 0 := by simp [nodes, Matrix.mulVec, dotProduct, hr]
  exact endpoint_coordinate_out_of_paid_probes (F:=acWordZeroSpace A q)
    h.hasQuadratureOrder pay c0
    (coeffEval_at_zero_row hr q) (fun _ hv => acWordZeroSpace_at_zero_row hr q hv)
    (fun i => h.zeroSpace_le_probe_ker (j:=q) (k:=i.val) (by have := i.isLt; omega)) live atOne

end Reverse
end RKResearch.Certified.Graded
