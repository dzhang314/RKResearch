module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockBandSixteen

@[expose] public section

/-! One closure at z=0, time five, radical coordinate 1.
The independently distributed quadratic weight formula refers
to fourteen signed original atom slots. No literal tape is copied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticDoubleBand16PilotExpected : ℤ :=
  4*quadraticDoubleHigh16First.getD 5 0+
  (10*quadraticDoubleHigh16Second.getD 5 0+54*quadraticDoubleHigh16Second.getD 4 0)+
  (36*quadraticDoubleHigh16Third.getD 5 0+360*quadraticDoubleHigh16Third.getD 4 0+
    1404*quadraticDoubleHigh16Third.getD 3 0)+
  (6*quadraticDoubleHigh17First.getD 5 0+54*quadraticDoubleHigh17First.getD 4 0)+
  (30*quadraticDoubleHigh17Second.getD 5 0+414*quadraticDoubleHigh17Second.getD 4 0+
    1404*quadraticDoubleHigh17Second.getD 3 0)+
  (36*quadraticDoubleHigh18.getD 5 0+756*quadraticDoubleHigh18.getD 4 0+
    4212*quadraticDoubleHigh18.getD 3 0)

theorem quadratic_double_band16_tape_pilot :
    (quadraticDoubleLiteralHigh16Tape 0 (5:Fin 6)).r=quadraticDoubleBand16PilotExpected := by
  rw [quadratic_double_literal_high16_tape_form]
  decide

theorem quadratic_double_literal_high16_scalar_pilot :
    (quadraticDoubleModelUnpack (MonicCoefficientModel.coeff (quadraticDoubleLiteralHigh16 0) (5:Fin 6))).r=
      quadraticDoubleBand16PilotExpected :=
  (congrArg QuadraticDoubleZ4.r
    (quadratic_double_tape_fit_unpack (quadratic_double_literal_high16_tape_fit 0) (5:Fin 6))).trans
      quadratic_double_band16_tape_pilot

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
