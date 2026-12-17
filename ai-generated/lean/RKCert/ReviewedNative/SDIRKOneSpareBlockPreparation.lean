module

public import RKCert.ReviewedNative.SDIRKOneSpareProbeUpgrade
public import RKCert.ReviewedNative.SDIRKTwoBankBlockPreparation
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The retained decoder at the original one-spare exact width -/

namespace RKResearch.Certified.SDIRKRetainedDecoder

open SDIRKInterpolationLayer

/-- Use one spare at each positive-deficit grade, paying precisely
the original probe-width schedule. The Hilbert start costs no probes. -/
theorem paid_oneSpare_blockPreparation {R : Type*} [CommRing R] {m eps B : ℕ}
    (large : 2≤m) (parity : eps≤1) (room : B≤m-1)
    (paid : IsUnit ((oldOrder m eps 0).factorial : R)) :
    BlockPreparation R m eps B := by
  refine paid_blockPreparation_of_upgrade (slots:=fun h => h+1) (cost:=probeWidth)
    ?_ (by simp [probeWidth]) ?_ large parity room paid
  · intro s p q r paid short cap A b hold D decode lower diag
    obtain ⟨U,closed,lo,di,_,_,D',good⟩ :=
      exists_oneSpare_probeUpgrade paid short cap hold D decode 1 lower diag
    exact ⟨appendRows A U 1,closed,lo,di,D',good⟩
  · intro j
    unfold probeWidth
    ring

end RKResearch.Certified.SDIRKRetainedDecoder
