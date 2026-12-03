module

public import RKPaidOrderedNodalGain
public import RKPaidReversePrimitiveFlag

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The rank gain at an invariant original reverse flag is genuinely
paid in every field, including those of positive characteristic. -/

namespace RKResearch.Certified.Graded.Reverse

open RKResearch Module Polynomial RKCert.Endpoint
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The original primitiveBack flag cannot stabilize at the stated
rank cost. Only finite rooted integer denominators are used. -/
theorem reverse_clock_invariant_gain_paid (ha : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder p A b) (n : ℕ) (pay : n + 2 ≤ p)
    (inv : (primitiveBack A b n).map (diag (reflectedClock A)) ≤ primitiveBack A b n) :
    finrank K (primitiveBack A b n) + (n + 2) / 2 ≤ finrank K (primitiveBack A b (n + 1)) := by
  let U := primitiveBack A b n
  let Z := primitiveBack A b (n + 1)
  let r := (n + 2) / 2
  have mask : MaskInvariant (reflectedClock A) U :=
    clock_mask_invariant (fun _ hv => inv (Submodule.mem_map_of_mem hv))
  have mass (v : Fin s → K) (hv : v ∈ U) : ∑ i, v i = 0 := by
    have h := mem_annih.mp (primitiveBack_annih ho 0 n (by omega) hv) _ (one_mem_treeSpace A 0)
    simpa only [row_apply, dotProduct, Pi.one_apply, mul_one] using h
  have rr : 2 * r ≤ n + 2 := by dsimp [r]; omega
  have enough := reverse_failed_clock_blocks ho U mask mass (rr.trans pay)
  exact ordered_hermite_outgoing_paid Fin.revPerm (mat A.transpose) (causal_transpose ha)
    (reflectedClock A) b U Z mask (adjointFlag_le_succ _ _)
    (fun _ hv => adjointFlag_transpose _ _ (Submodule.mem_map_of_mem hv))
    r (fun k kp ku => (ho.natCast_isUnit kp (ku.trans (rr.trans pay))).ne_zero)
    enough (fun P hp => reverse_primitive_flag_paid ho (n + 1) (by omega) P (by omega))

end
end RKResearch.Certified.Graded.Reverse
