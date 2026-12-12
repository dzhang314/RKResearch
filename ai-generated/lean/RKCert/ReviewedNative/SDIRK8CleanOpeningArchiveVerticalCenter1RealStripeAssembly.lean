module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RealStripePilot

@[expose] public section

/-! Finish the real tape from its other five stripes. Each decision
selects one stripe, so no long packed expression is evaluated.
The accepted lowest stripe and six-digit q18 read are reused. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open VerticalCenter2Cross (mulReal)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

/-- The six proved scalar reads exhaust the two tapes, including
the terminal padded stripe. This proof is independent of their data. -/
theorem center_one_six_stripe_tapes_eq {a b : ZP}
    (la : a.length=6) (lb : b.length=6)
    (h0 : a.getD 0 0=b.getD 0 0) (h1 : a.getD 1 0=b.getD 1 0)
    (h2 : a.getD 2 0=b.getD 2 0) (h3 : a.getD 3 0=b.getD 3 0)
    (h4 : a.getD 4 0=b.getD 4 0) (h5 : a.getD 5 0=b.getD 5 0) : a=b := by
  apply List.ext_getElem (la.trans lb.symm)
  intro i ia ib
  have hi : i<6 := by simpa only [la] using ia
  have same : a.getD i 0=b.getD i 0 := by
    rcases i with _ | i
    · exact h0
    rcases i with _ | i
    · exact h1
    rcases i with _ | i
    · exact h2
    rcases i with _ | i
    · exact h3
    rcases i with _ | i
    · exact h4
    rcases i with _ | i
    · exact h5
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 6 i) hi)
  simpa only [List.getD_eq_getElem?_getD,getElem?_pos a i ia,
    getElem?_pos b i ib,Option.getD_some] using same

private abbrev rhsReal : ZP := centerOneRhsRealTape (centerOnePackedRadix:ℤ)

private theorem left_length : centerOneLeftRealTape.length=6 := by decide
private theorem right_length : rhsReal.length=6 := by decide

private theorem real_stripe_one : centerOneLeftRealTape.getD 1 0=rhsReal.getD 1 0 := by decide
private theorem real_stripe_two : centerOneLeftRealTape.getD 2 0=rhsReal.getD 2 0 := by decide
private theorem real_stripe_three : centerOneLeftRealTape.getD 3 0=rhsReal.getD 3 0 := by decide
private theorem real_stripe_four : centerOneLeftRealTape.getD 4 0=rhsReal.getD 4 0 := by decide
private theorem real_stripe_five : centerOneLeftRealTape.getD 5 0=rhsReal.getD 5 0 := by decide

theorem center_one_real_tapes_eq :
    centerOneLeftRealTape=centerOneRhsRealTape (centerOnePackedRadix:ℤ) :=
  center_one_six_stripe_tapes_eq left_length right_length
    (by simpa only [List.headD_eq_getD] using center_one_real_stripe_zero)
    real_stripe_one real_stripe_two real_stripe_three real_stripe_four real_stripe_five

/-- The signed exact comparison in the original real projection
at the common radix. This is not the independent norm check. -/
theorem center_one_real_packed_read :
    (centerOneAllRealValues.map Prod.fst).sum=
      Packing.read (centerOnePackedRadix:ℤ) (mulReal centerOneCubicQ actualH1) := by
  calc
    _=eval centerOneLeftRealTape ((centerOnePackedRadix:ℤ)^8) :=
      center_one_left_real_tape_read
    _=eval (centerOneRhsRealTape (centerOnePackedRadix:ℤ)) ((centerOnePackedRadix:ℤ)^8) :=
      congrArg (fun t : ZP=>eval t ((centerOnePackedRadix:ℤ)^8)) center_one_real_tapes_eq
    _=_ := center_one_rhs_real_tape_read (centerOnePackedRadix:ℤ)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
