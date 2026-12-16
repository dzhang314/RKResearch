module

public import RKCert.ReviewedNative.PaidLocalizationTwoBank
public import RKCert.ReviewedNative.SDIRKRetainedDecoderBlockSchedule
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Literal zero-output probes and the two-bank decoder upgrade -/

namespace RKResearch.Certified.SDIRKRetainedDecoder

open FiniteRootedTree TwoDonorDense SDIRKInterpolationLayer PaidRingMomentDecoder
open scoped Matrix

variable {R : Type*} [CommRing R] {s n p q r : ℕ}

/-- The diagonal-only append is a literal closed extension
for the existing fold/decoder persistence interface. -/
theorem appendRows_closedPrefix (A : Matrix (Fin s) (Fin s) R)
    (U : Matrix (Fin n) (Fin s) R) (γ : R) :
    ClosedPrefix A (appendRows A U γ) := by
  constructor
  · intro i j
    simp only [appendRows, Fin.addCases_left]
  · intro i j
    simp only [appendRows, Fin.addCases_left, Fin.addCases_right]

/-- The square paid Hilbert bank needs no stage observations. -/
theorem exists_paid_hilbert_ringDecoder (paid : IsUnit (p.factorial : R))
    (cap : q+(q+1)≤p) {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (hold : HasOrder p A b) :
    ∃ D : Matrix (Fin (q+1)) (Fin s) R, Decodes A D := by
  obtain ⟨_, plan⟩ := exists_paid_two_bank_decoder_plan (ι:=Fin s) (r:=q) paid le_rfl cap
  let _ : IsEmpty (Fin (q-q) ⊕ Fin (q-q)) := by rw [Nat.sub_self]; infer_instance
  exact plan hold isEmptyElim (funext fun i => isEmptyElim i) (fun i => isEmptyElim i)

/-- Literal append receipts for any chosen scalar clock plan.
The rank selection is independent of the actual physical probes. -/
theorem append_decoder_probe_receipt
    (paid : IsUnit (p.factorial : R)) (width : q+1≤p)
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} (hold : HasOrder p A b)
    (D : Matrix (Fin (q+1)) (Fin s) R) (decode : Decodes A D)
    (γ : R) (lower : A.IsLowerTriangular) (diag : ∀ i, A i i = γ)
    (x : Fin n → R) :
    let U := decodedProbeFeed paid width D x γ
    let B := appendRows A U γ
    ClosedPrefix A B ∧ B.IsLowerTriangular ∧ (∀ i, B i i = γ) ∧
      HasOrder p B (padWeights n b) ∧
      ∀ i, clocks B (Fin.natAdd s i) = x i ∧ PureAt B (Fin.natAdd s i) (q+2) := by
  let U := decodedProbeFeed paid width D x γ
  have closed := appendRows_closedPrefix A U γ
  obtain ⟨newLower,newDiag⟩ := appendRows_chronological A U γ lower diag
  exact ⟨closed,newLower,newDiag,(closed.hasOrder_pad b p).mpr hold,
    appendRows_pure_of_decoder paid width A D decode x γ⟩

/-- One genuine probe upgrade. Starting with a decoder through q+1,
append exactly two banks of q+1-r physical rows, each pure through
q+2. Their zero old-output weights and closed prefix preserve the
old order and all old clocks. The same two-bank CRT plan recovers
a decoder through q+2 from the actual enlarged tableau. -/
theorem exists_twoBank_probeUpgrade
    (paid : IsUnit (p.factorial : R)) (rows : r≤q+1) (cap : (q+1)+(r+1)≤p)
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} (hold : HasOrder p A b)
    (D : Matrix (Fin (q+1)) (Fin s) R) (decode : Decodes A D)
    (γ : R) (lower : A.IsLowerTriangular) (diag : ∀ i, A i i = γ) :
    let h := q+1-r
    ∃ U : Matrix (Fin (h+h)) (Fin s) R,
      let B := appendRows A U γ
      ClosedPrefix A B ∧ B.IsLowerTriangular ∧ (∀ i, B i i = γ) ∧
        HasOrder p B (padWeights (h+h) b) ∧
        (∀ i : Fin (h+h), PureAt B (Fin.natAdd s i) (q+2)) ∧
        ∃ D' : Matrix (Fin (q+2)) (Fin (s+(h+h))) R, Decodes B D' := by
  let h := q+1-r
  have width : q+1≤p := by omega
  obtain ⟨clock, plan⟩ := exists_paid_two_bank_decoder_plan (ι:=Fin (s+(h+h))) paid rows cap
  let e : Fin h ⊕ Fin h ≃ Fin (h+h) := finSumFinEquiv
  let x : Fin (h+h) → R := clock ∘ e.symm
  let U := decodedProbeFeed paid width D x γ
  let B := appendRows A U γ
  obtain ⟨closed, newLower, newDiag, keep, pure⟩ :=
    append_decoder_probe_receipt paid width hold D decode γ lower diag x
  let sample : Fin h ⊕ Fin h → Fin (s+(h+h)) := Fin.natAdd s ∘ e
  have actual : (fun j => clocks B (sample j)) = clock := by
    funext j
    exact (pure (e j)).1.trans (congrArg clock (e.symm_apply_apply j))
  have selected : ∀ i, PureAt B (sample i) (q+2) := fun i => (pure (e i)).2
  have result : ∃ D' : Matrix (Fin (q+2)) (Fin (s+(h+h))) R, Decodes B D' :=
    plan keep sample actual selected
  exact ⟨U, closed, newLower, newDiag, keep, fun i => (pure i).2, result⟩

end RKResearch.Certified.SDIRKRetainedDecoder
