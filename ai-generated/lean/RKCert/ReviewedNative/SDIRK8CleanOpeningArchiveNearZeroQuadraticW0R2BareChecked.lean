module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2BareThreeChecked
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAPilot
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Combine just the four already-checked bare r2 remainders
in radical order. The bare signed difference is valid in any
29-slot time quotient with the stated quartic relation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)

def quadraticW0R2BareCheckedTape : QuadraticTimeTapes :=
  ![quadraticW0R2BareZeroRemainder,quadraticW0R2BareOneRemainder,
    quadraticW0R2BareTwoRemainder,quadraticW0R2BareThreeRemainder]

theorem quadratic_w0_r2_bare_checked_length (j : Fin 4) :
    (quadraticW0R2BareCheckedTape j).length=29 := by
  fin_cases j
  · exact quadratic_w0_r2_bare_zero_literal_lengths.1
  · exact quadratic_w0_r2_bare_one_literal_lengths.1
  · exact quadratic_w0_r2_bare_two_literal_lengths.1
  · exact quadratic_w0_r2_bare_three_literal_lengths.1

theorem quadratic_w0_r2_bare_checked_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^29=0) :
    quadraticTapeRead t z quadraticW0R2BareCheckedTape=
      quadraticTapeRead t z quadraticW0R2AffineLiteral*quadraticTapeRead t z quadraticW0R2BareD-
        quadraticTapeRead t z quadraticW0R2Guard29Literal*quadraticTapeRead t z quadraticW0R2BareHP := by
  have e0:=quadratic_w0_r2_bare_zero_remainder_read t nil
  have e1 : IntegerPolyRootReplay.Packing.read t (quadraticW0R2BareLimbExpr 1)=
      eval quadraticW0R2BareOneRemainder t := by
    rw [quadratic_w0_r2_bare_limb_one_eq]
    exact quadratic_w0_r2_bare_one_remainder_read t nil
  have e2:=quadratic_w0_r2_bare_two_remainder_read t nil
  have e3:=quadratic_w0_r2_bare_three_remainder_read t nil
  have h:=quadratic_r0_cross_radical_read t z hz quadraticW0R2AffineLiteral quadraticW0R2BareD
    quadraticW0R2Guard29Literal quadraticW0R2BareHP
  change quadraticTapeRead t z (fun j=>IntegerPolyRootReplay.Packing.data (quadraticW0R2BareLimbExpr j))=_
    at h
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,e0,e1,e2,e3] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
