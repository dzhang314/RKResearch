module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTapeStep
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralStages

@[expose] public section

/-! Structural induction for the stock countdown. A row's
powers of two belong to the inner countdown; the outer
continuation consumes any independently fitted six-slot tail. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (ZP)
open VerticalHistorical (i38JetTail)

def quadraticDoubleTapeZero : QuadraticDoubleTimeTape :=
  fun _ => QuadraticDoubleZ4.ofInt 0

private theorem double_tape_fit_zero : QuadraticDoubleTapeFit 0 quadraticDoubleTapeZero := by
  intro j
  rw [quadraticDoubleTapeZero,quadratic_double_pack_int,Int.cast_zero]
  change MonicCoefficientModel.coeff
    (MonicCoefficientModel.constant (m:=i38JetTail QuadraticDoubleRadical 5) (0:QuadraticDoubleRadical)) j=0
  simp only [MonicCoefficientModel.constant,MonicCoefficientModel.coeff_ofCoeffs,ite_self]

theorem quadratic_double_tape_scale_one (p : QuadraticDoubleTimeTape) :
    quadraticDoubleTapeScale 1 p=p := by
  funext j
  change (p j).scale 1=p j
  cases p j
  simp only [QuadraticDoubleZ4.scale,one_mul]

private theorem double_tape_countdown_atom (n : ℕ) (p : ZP) :
    QuadraticDoubleTapeFit
      ((2:QuadraticDoubleTimeModel)^n*IntegerPolyRootReplay.eval (p.take 6) quadraticDoubleLiteralTime)
      (quadraticDoubleTapeScale ((2:ℤ)^n) (quadraticDoubleTapeAtom p)) := by
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    quadratic_double_tape_fit_scale ((2:ℤ)^n) (quadratic_double_tape_fit_atom p)

def quadraticDoubleTapeRow (w : QuadraticDoubleTimeWeights) : ℕ → List ZP → QuadraticDoubleTimeTape
  | _,[] => quadraticDoubleTapeZero
  | n,[p] => quadraticDoubleTapeScale ((2:ℤ)^n) (quadraticDoubleTapeAtom p)
  | n,p::q::qs => quadraticDoubleTapeAdd (quadraticDoubleTapeScale ((2:ℤ)^n) (quadraticDoubleTapeAtom p))
      (quadraticDoubleTapeSparseMul w (quadraticDoubleTapeRow w (n-1) (q::qs)))

theorem quadratic_double_tape_row_fit (w : QuadraticDoubleTimeWeights) (n : ℕ) (p : List ZP) :
    QuadraticDoubleTapeFit
      (quadraticDoubleScaledRow quadraticDoubleLiteralTime (quadraticDoubleSparseWeights w) n p)
      (quadraticDoubleTapeRow w n p) := by
  induction p generalizing n with
  | nil => exact double_tape_fit_zero
  | cons a p ih =>
    cases p with
    | nil =>
      simp only [quadraticDoubleScaledRow,quadraticDoubleTapeRow,mul_zero,add_zero]
      exact double_tape_countdown_atom n a
    | cons b p =>
      change QuadraticDoubleTapeFit
        ((2:QuadraticDoubleTimeModel)^n*IntegerPolyRootReplay.eval (a.take 6) quadraticDoubleLiteralTime+
          quadraticDoubleSparseWeights w*
            quadraticDoubleScaledRow quadraticDoubleLiteralTime (quadraticDoubleSparseWeights w) (n-1) (b::p))
        (quadraticDoubleTapeAdd (quadraticDoubleTapeScale ((2:ℤ)^n) (quadraticDoubleTapeAtom a))
          (quadraticDoubleTapeSparseMul w (quadraticDoubleTapeRow w (n-1) (b::p))))
      exact quadratic_double_tape_horner_step w (double_tape_countdown_atom n a) (ih (n-1))

def quadraticDoubleTapeContinue (w x : QuadraticDoubleTimeWeights) :
    ℕ → List (List ZP) → QuadraticDoubleTimeTape → QuadraticDoubleTimeTape
  | _,[],p => p
  | n,row::rows,p => quadraticDoubleTapeAdd (quadraticDoubleTapeRow w n row)
      (quadraticDoubleTapeSparseMul x (quadraticDoubleTapeContinue w x (n-1) rows p))

/-- An arbitrary validated tail can be used in an arbitrary
prefix, without normalizing any concrete intermediate circuit. -/
theorem quadratic_double_tape_continue_fit (w x : QuadraticDoubleTimeWeights) (n : ℕ)
    (rows : List (List ZP)) {p : QuadraticDoubleTimeModel} {P : QuadraticDoubleTimeTape}
    (fit : QuadraticDoubleTapeFit p P) :
    QuadraticDoubleTapeFit
      (quadraticDoubleScaledContinue quadraticDoubleLiteralTime
        (quadraticDoubleSparseWeights w) (quadraticDoubleSparseWeights x) n rows p)
      (quadraticDoubleTapeContinue w x n rows P) := by
  induction rows generalizing n with
  | nil => exact fit
  | cons row rows ih =>
    exact quadratic_double_tape_horner_step x (quadratic_double_tape_row_fit w n row) (ih (n-1))

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
