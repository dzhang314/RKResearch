module

public import RKCert.ReviewedNative.SDIRK8ClockTensorNilpotentCut
public import RKCert.ReviewedNative.SDIRK8ValuationClockP18
import Mathlib.Tactic.Ring

@[expose] public section

/-! First stock canonical face band, at its original outer
offset 18. The four signed diagonal coefficients are selected
directly from q18; neither opening variable is specialized. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
open IntegerPolyRootReplay

theorem canonical_q18_head_four :
    truncateTensorDiagonals 4 [SymmetricSource.q18]=[[[832,-243200,34270976,-3102883840]]] := rfl

theorem canonical_q18_width_four_band {R : Type*} [CommRing R] (t a b : R) (nil : t^4=0) :
    b^18*tensorValue t a b [SymmetricSource.q18]=
      b^18*(832-243200*t+34270976*t^2-3102883840*t^3) := by
  rw [tensor_value_nilpotent_diagonal_cut t a b 4 nil,canonical_q18_head_four]
  simp only [tensorValue,List.map_cons,List.map_nil,horner,eval,mul_zero,add_zero,
    Int.cast_ofNat,Int.cast_neg]
  ring

end RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
