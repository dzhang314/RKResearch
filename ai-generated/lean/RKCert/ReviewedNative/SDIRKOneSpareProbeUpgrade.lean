module

public import RKCert.ReviewedNative.PaidRingOneSpareDecoder
public import RKCert.ReviewedNative.SDIRKTwoBankProbeUpgrade
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Actual zero-output physical upgrade from one-spare integer clocks -/

namespace RKResearch.Certified.SDIRKRetainedDecoder

open TwoDonorDense SDIRKInterpolationLayer PaidRingMomentDecoder
open scoped Matrix

variable {R : Type*} [CommRing R] {s p q r : ℕ}

/-- If the next decoder has a positive paid evaluation deficit h,
append exactly h+1 literal pure zero-output rows at the selected
integer clocks. When h is zero the paid Hilbert bootstrap already
needs no rows. No current row or old output is replaced. -/
theorem exists_oneSpare_probeUpgrade
    (paid : IsUnit (p.factorial : R)) (short : r<q+1) (cap : (q+1)+(r+1)≤p)
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} (hold : HasOrder p A b)
    (D : Matrix (Fin (q+1)) (Fin s) R) (decode : Decodes A D)
    (γ : R) (lower : A.IsLowerTriangular) (diag : ∀ i, A i i = γ) :
    let h := q+1-r
    ∃ U : Matrix (Fin (h+1)) (Fin s) R,
      let B := appendRows A U γ
      ClosedPrefix A B ∧ B.IsLowerTriangular ∧ (∀ i, B i i = γ) ∧
        HasOrder p B (padWeights (h+1) b) ∧
        (∀ i : Fin (h+1), PureAt B (Fin.natAdd s i) (q+2)) ∧
        ∃ D' : Matrix (Fin (q+2)) (Fin (s+(h+1))) R, Decodes B D' := by
  let h := q+1-r
  have width : q+1≤p := by omega
  obtain ⟨clock, plan⟩ :=
    exists_paid_oneSpare_integer_decoder_plan (ι:=Fin (s+(h+1))) paid short.le cap
  let x : Fin (h+1) → R := fun i => (clock i : R)
  let U := decodedProbeFeed paid width D x γ
  let B := appendRows A U γ
  obtain ⟨closed, lo, di, keep, pure⟩ :=
    append_decoder_probe_receipt paid width hold D decode γ lower diag x
  have result : ∃ D' : Matrix (Fin (q+2)) (Fin (s+(h+1))) R, Decodes B D' :=
    plan keep (Fin.natAdd s) (funext fun i => (pure i).1) (fun i => (pure i).2)
  exact ⟨U,closed,lo,di,keep,fun i => (pure i).2,result⟩

end RKResearch.Certified.SDIRKRetainedDecoder
