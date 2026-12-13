module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockBandZeroGuard
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPrefixGuard01
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPrefixGuard03
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPrefixGuard05
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPrefixGuard07
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPrefixGuard10

@[expose] public section

/-! Fold the already proved q0–q15 facts into the exact
prefix used in TerminalTape. No deck guard is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock

theorem quadratic_double_literal_prefix_rows :
    SymmetricSource.coefficients.take 16=
      [SymmetricSource.q0,SymmetricSource.q1,SymmetricSource.q2,SymmetricSource.q3,
        SymmetricSource.q4,SymmetricSource.q5,SymmetricSource.q6,SymmetricSource.q7,
        SymmetricSource.q8,SymmetricSource.q9,SymmetricSource.q10,SymmetricSource.q11,
        SymmetricSource.q12,SymmetricSource.q13,SymmetricSource.q14,SymmetricSource.q15] := rfl

theorem quadratic_double_literal_prefix_slots_guard :
    quadraticDoubleDeckSlotsGuard (SymmetricSource.coefficients.take 16)=true := by
  have h :=
    quadratic_double_deck_slots_cons quadratic_double_q0_band_slots_guard
      (quadratic_double_deck_slots_cons quadratic_double_q1_band_slots_guard
        (quadratic_double_deck_slots_cons quadratic_double_q2_band_slots_guard
          (quadratic_double_deck_slots_cons quadratic_double_q3_band_slots_guard
            (quadratic_double_deck_slots_cons quadratic_double_q4_band_slots_guard
              (quadratic_double_deck_slots_cons quadratic_double_q5_band_slots_guard
                (quadratic_double_deck_slots_cons quadratic_double_q6_band_slots_guard
                  (quadratic_double_deck_slots_cons quadratic_double_q7_band_slots_guard
                    (quadratic_double_deck_slots_cons quadratic_double_q8_band_slots_guard
                      (quadratic_double_deck_slots_cons quadratic_double_q9_band_slots_guard
                        (quadratic_double_deck_slots_cons quadratic_double_q10_band_slots_guard
                          (quadratic_double_deck_slots_cons quadratic_double_q11_band_slots_guard
                            (quadratic_double_deck_slots_cons quadratic_double_q12_band_slots_guard
                              (quadratic_double_deck_slots_cons quadratic_double_q13_band_slots_guard
                                (quadratic_double_deck_slots_cons quadratic_double_q14_band_slots_guard
                                  (quadratic_double_deck_slots_cons quadratic_double_q15_band_slots_guard
                                    (quadratic_double_deck_slots_nil))))))))))))))))
  exact (congrArg quadraticDoubleDeckSlotsGuard quadratic_double_literal_prefix_rows).trans h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
