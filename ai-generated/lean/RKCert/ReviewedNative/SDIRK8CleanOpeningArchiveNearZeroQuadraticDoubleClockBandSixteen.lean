module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockBandFold
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockHighTwoTape
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Advance the literal tensor cut from 17 to 16. Each
quantity is still a six-slot tape with four exact integer
coordinates. The original q16 atoms are referenced, not copied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock
open IntegerPolyRootReplay (ZP)

def quadraticDoubleHigh16First : ZP := SymmetricSource.q16.getD 0 []
def quadraticDoubleHigh16Second : ZP := SymmetricSource.q16.getD 1 []
def quadraticDoubleHigh16Third : ZP := SymmetricSource.q16.getD 2 []

theorem quadratic_double_high16_atoms :
    SymmetricSource.q16=[quadraticDoubleHigh16First,quadraticDoubleHigh16Second,quadraticDoubleHigh16Third] := rfl

noncomputable def quadraticDoubleLiteralHigh16 (z : ℤ) : QuadraticDoubleTimeModel :=
  quadraticDoubleScaledTensor quadraticDoubleLiteralTime
    (quadraticDoubleLiteralX z) (quadraticDoubleLiteralY z) 2
    [SymmetricSource.q16,SymmetricSource.q17,SymmetricSource.q18]

def quadraticDoubleLiteralHigh16Tape (z : ℤ) : QuadraticDoubleTimeTape :=
  quadraticDoubleTapeContinue (quadraticDoubleLiteralXWeights z) (quadraticDoubleLiteralYWeights z)
    2 [SymmetricSource.q16] (quadraticDoubleLiteralHighTwoTape z)

theorem quadratic_double_literal_high16_tape_fit (z : ℤ) :
    QuadraticDoubleTapeFit (quadraticDoubleLiteralHigh16 z) (quadraticDoubleLiteralHigh16Tape z) := by
  have h := quadratic_double_scaled_tensor_continue quadraticDoubleLiteralTime
    (quadraticDoubleLiteralX z) (quadraticDoubleLiteralY z) 2
    [SymmetricSource.q16] [SymmetricSource.q17,SymmetricSource.q18]
  change quadraticDoubleLiteralHigh16 z=quadraticDoubleScaledContinue quadraticDoubleLiteralTime
    (quadraticDoubleLiteralX z) (quadraticDoubleLiteralY z) 2
    [SymmetricSource.q16] (quadraticDoubleLiteralHighTwo z) at h
  rw [h,quadratic_double_literal_x_sparse,quadratic_double_literal_y_sparse,quadraticDoubleLiteralHigh16Tape]
  exact quadratic_double_tape_continue_fit (quadraticDoubleLiteralXWeights z)
    (quadraticDoubleLiteralYWeights z) 2 [SymmetricSource.q16] (quadratic_double_literal_high_two_tape_fit z)

/-- For one shallow numerical gate, there is no multiplication
by an empty tail, and the innermost weighted atom is linear. -/
theorem quadratic_double_literal_high16_tape_form (z : ℤ) :
    quadraticDoubleLiteralHigh16Tape z=
      quadraticDoubleTapeAdd
        (quadraticDoubleTapeAdd (quadraticDoubleTapeScale 4 (quadraticDoubleTapeAtom quadraticDoubleHigh16First))
          (quadraticDoubleTapeSparseMul (quadraticDoubleLiteralXWeights z)
            (quadraticDoubleTapeAdd (quadraticDoubleTapeScale 2 (quadraticDoubleTapeAtom quadraticDoubleHigh16Second))
              (quadraticDoubleTapeSparseAtom (quadraticDoubleLiteralXWeights z) quadraticDoubleHigh16Third))))
        (quadraticDoubleTapeSparseMul (quadraticDoubleLiteralYWeights z) (quadraticDoubleLiteralHighTwoTape z)) := by
  have p : (2:ℤ)^2=4 := by norm_num
  simp only [quadraticDoubleLiteralHigh16Tape,quadratic_double_high16_atoms,quadraticDoubleTapeContinue,
    quadraticDoubleTapeRow,Nat.reduceSub,p,pow_one,pow_zero,quadratic_double_tape_scale_one,
    quadratic_double_tape_sparse_atom]

theorem quadratic_double_literal_tensor_from_high16_tape (z : ℤ) :
    quadraticDoubleLiteralTensor z=
      quadraticDoubleScaledContinue quadraticDoubleLiteralTime
        (quadraticDoubleSparseWeights (quadraticDoubleLiteralXWeights z))
        (quadraticDoubleSparseWeights (quadraticDoubleLiteralYWeights z)) 18
        (SymmetricSource.coefficients.take 16)
        (quadraticDoubleTapeModel (quadraticDoubleLiteralHigh16Tape z)) := by
  let T := quadraticDoubleScaledTensor quadraticDoubleLiteralTime (quadraticDoubleLiteralX z)
    (quadraticDoubleLiteralY z)
  have h : T 18 SymmetricSource.coefficients=
      T 18 (SymmetricSource.coefficients.take 16++SymmetricSource.coefficients.drop 16) :=
    congrArg (T 18) (List.take_append_drop 16 SymmetricSource.coefficients).symm
  have r := quadratic_double_scaled_tensor_continue quadraticDoubleLiteralTime
    (quadraticDoubleLiteralX z) (quadraticDoubleLiteralY z) 18
    (SymmetricSource.coefficients.take 16) (SymmetricSource.coefficients.drop 16)
  change T 18 (SymmetricSource.coefficients.take 16++SymmetricSource.coefficients.drop 16)=
    quadraticDoubleScaledContinue quadraticDoubleLiteralTime
      (quadraticDoubleLiteralX z) (quadraticDoubleLiteralY z) 18 (SymmetricSource.coefficients.take 16)
      (quadraticDoubleLiteralHigh16 z) at r
  change T 18 SymmetricSource.coefficients=_
  rw [h,r,quadratic_double_literal_x_sparse,quadratic_double_literal_y_sparse,
    quadratic_double_tape_fit_replace (quadratic_double_literal_high16_tape_fit z)]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
