module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockBandSixteen

@[expose] public section

/-! One distinct raw coordinate: z=1, time five, basis ab.
The independently distributed weight includes the quadratic
time part of the actual two affine tensor arguments. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticDoubleBand16PlusAbExpected : ℤ :=
  (4*quadraticDoubleHigh16Third.getD 5 0+60*quadraticDoubleHigh16Third.getD 4 0)+
  (2*quadraticDoubleHigh17First.getD 5 0+30*quadraticDoubleHigh17First.getD 4 0)+
  (10*quadraticDoubleHigh17Second.getD 5 0+204*quadraticDoubleHigh17Second.getD 4 0+
    814*quadraticDoubleHigh17Second.getD 3 0+60*quadraticDoubleHigh17Second.getD 2 0)+
  (12*quadraticDoubleHigh18.getD 5 0+288*quadraticDoubleHigh18.getD 4 0+
    1628*quadraticDoubleHigh18.getD 3 0+120*quadraticDoubleHigh18.getD 2 0)

theorem quadratic_double_band16_plus_ab_tape_pilot :
    (quadraticDoubleLiteralHigh16Tape 1 (5:Fin 6)).v=quadraticDoubleBand16PlusAbExpected := by
  rw [quadratic_double_literal_high16_tape_form]
  decide

theorem quadratic_double_literal_high16_plus_ab_pilot :
    (quadraticDoubleModelUnpack (MonicCoefficientModel.coeff (quadraticDoubleLiteralHigh16 1) (5:Fin 6))).v=
      quadraticDoubleBand16PlusAbExpected :=
  (congrArg QuadraticDoubleZ4.v
    (quadratic_double_tape_fit_unpack (quadratic_double_literal_high16_tape_fit 1) (5:Fin 6))).trans
      quadratic_double_band16_plus_ab_tape_pilot

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
