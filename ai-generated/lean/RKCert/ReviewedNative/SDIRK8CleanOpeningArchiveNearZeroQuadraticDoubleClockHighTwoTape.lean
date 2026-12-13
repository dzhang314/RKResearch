module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTapeStep
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralStages

@[expose] public section

/-! Canonical bands 17 and 18 at both literal samples. The
actual tensor tail begins at countdown one; no outer weight
from the bands still to be processed is baked into this tape. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock

def quadraticDoubleLiteralXWeights (z : ℤ) : QuadraticDoubleTimeWeights :=
  ⟨⟨5,2,1,0⟩,⟨27,0,15,0⟩,⟨2*z,0,0,0⟩⟩

def quadraticDoubleLiteralYWeights (z : ℤ) : QuadraticDoubleTimeWeights :=
  ⟨⟨3,3,1,1⟩,⟨27,27,15,15⟩,⟨2*z,2*z,0,0⟩⟩

theorem quadratic_double_literal_x_sparse (z : ℤ) :
    quadraticDoubleLiteralX z=quadraticDoubleSparseWeights (quadraticDoubleLiteralXWeights z) := rfl

theorem quadratic_double_literal_y_sparse (z : ℤ) :
    quadraticDoubleLiteralY z=quadraticDoubleSparseWeights (quadraticDoubleLiteralYWeights z) := rfl

noncomputable def quadraticDoubleLiteralHigh17Row (z : ℤ) : QuadraticDoubleTimeModel :=
  quadraticDoubleScaledRow quadraticDoubleLiteralTime (quadraticDoubleLiteralX z) 1 SymmetricSource.q17

noncomputable def quadraticDoubleLiteralHigh18Row (z : ℤ) : QuadraticDoubleTimeModel :=
  quadraticDoubleScaledRow quadraticDoubleLiteralTime (quadraticDoubleLiteralX z) 0 SymmetricSource.q18

def quadraticDoubleLiteralHigh17Tape (z : ℤ) : QuadraticDoubleTimeTape :=
  quadraticDoubleTapeAdd (quadraticDoubleTapeScale 2 (quadraticDoubleTapeAtom quadraticDoubleHigh17First))
    (quadraticDoubleTapeSparseAtom (quadraticDoubleLiteralXWeights z) quadraticDoubleHigh17Second)

def quadraticDoubleLiteralHigh18Tape : QuadraticDoubleTimeTape :=
  quadraticDoubleTapeAtom quadraticDoubleHigh18

def quadraticDoubleLiteralHighTwoTape (z : ℤ) : QuadraticDoubleTimeTape :=
  quadraticDoubleTapeAdd (quadraticDoubleLiteralHigh17Tape z)
    (quadraticDoubleTapeSparseAtom (quadraticDoubleLiteralYWeights z) quadraticDoubleHigh18)

private theorem double_literal_high17_form (z : ℤ) :
    quadraticDoubleLiteralHigh17Row z=
      2*IntegerPolyRootReplay.eval (quadraticDoubleHigh17First.take 6) quadraticDoubleLiteralTime+
      quadraticDoubleLiteralX z*IntegerPolyRootReplay.eval (quadraticDoubleHigh17Second.take 6)
        quadraticDoubleLiteralTime := by
  have h : SymmetricSource.q17=[quadraticDoubleHigh17First,quadraticDoubleHigh17Second] := rfl
  rw [quadraticDoubleLiteralHigh17Row,h]
  simp only [quadraticDoubleScaledRow,Nat.reduceSub,pow_zero,pow_one,one_mul,mul_zero,add_zero]

private theorem double_literal_high18_form (z : ℤ) :
    quadraticDoubleLiteralHigh18Row z=
      IntegerPolyRootReplay.eval (quadraticDoubleHigh18.take 6) quadraticDoubleLiteralTime := by
  have h : SymmetricSource.q18=[quadraticDoubleHigh18] := rfl
  rw [quadraticDoubleLiteralHigh18Row,h]
  simp only [quadraticDoubleScaledRow,pow_zero,one_mul,mul_zero,add_zero]

theorem quadratic_double_literal_high17_tape_fit (z : ℤ) :
    QuadraticDoubleTapeFit (quadraticDoubleLiteralHigh17Row z) (quadraticDoubleLiteralHigh17Tape z) := by
  have a : QuadraticDoubleTapeFit
      (2*IntegerPolyRootReplay.eval (quadraticDoubleHigh17First.take 6) quadraticDoubleLiteralTime)
      (quadraticDoubleTapeScale 2 (quadraticDoubleTapeAtom quadraticDoubleHigh17First)) := by
    simpa only [Int.cast_ofNat] using
      quadratic_double_tape_fit_scale (2:ℤ) (quadratic_double_tape_fit_atom quadraticDoubleHigh17First)
  rw [double_literal_high17_form,quadratic_double_literal_x_sparse]
  exact quadratic_double_tape_fit_add a
    (quadratic_double_tape_fit_sparse_atom (quadraticDoubleLiteralXWeights z) quadraticDoubleHigh17Second)

theorem quadratic_double_literal_high18_tape_fit (z : ℤ) :
    QuadraticDoubleTapeFit (quadraticDoubleLiteralHigh18Row z) quadraticDoubleLiteralHigh18Tape := by
  rw [double_literal_high18_form]
  exact quadratic_double_tape_fit_atom quadraticDoubleHigh18

theorem quadratic_double_literal_high_two_tape_fit (z : ℤ) :
    QuadraticDoubleTapeFit (quadraticDoubleLiteralHighTwo z) (quadraticDoubleLiteralHighTwoTape z) := by
  have h : quadraticDoubleLiteralHighTwo z=quadraticDoubleLiteralHigh17Row z+
      quadraticDoubleLiteralY z*quadraticDoubleLiteralHigh18Row z := by
    rw [quadratic_double_literal_high_two_exact,double_literal_high17_form,double_literal_high18_form]
  rw [h,quadratic_double_literal_y_sparse]
  have h₁ := quadratic_double_tape_horner_step (quadraticDoubleLiteralYWeights z)
    (quadratic_double_literal_high17_tape_fit z) (quadratic_double_literal_high18_tape_fit z)
  change QuadraticDoubleTapeFit _ (quadraticDoubleTapeAdd (quadraticDoubleLiteralHigh17Tape z)
    (quadraticDoubleTapeSparseAtom (quadraticDoubleLiteralYWeights z) quadraticDoubleHigh18))
  simpa only [quadraticDoubleLiteralHigh18Tape,quadratic_double_tape_sparse_atom] using h₁

/-- The already-bound two bands can be replaced by their six-slot
literal tape before any remaining Horner stage is checked. -/
theorem quadratic_double_literal_tensor_from_high_two_tape (z : ℤ) :
    quadraticDoubleLiteralTensor z=
      quadraticDoubleScaledContinue quadraticDoubleLiteralTime
        (quadraticDoubleSparseWeights (quadraticDoubleLiteralXWeights z))
        (quadraticDoubleSparseWeights (quadraticDoubleLiteralYWeights z)) 18
        (SymmetricSource.coefficients.take 17)
        (quadraticDoubleTapeModel (quadraticDoubleLiteralHighTwoTape z)) := by
  rw [quadratic_double_literal_tensor_high_two,quadratic_double_literal_x_sparse,
    quadratic_double_literal_y_sparse,quadratic_double_tape_fit_replace (quadratic_double_literal_high_two_tape_fit z)]

theorem quadratic_double_literal_output_of_tape_fit (z : ℤ) (q : QuadraticDoubleTimeTape)
    (h : QuadraticDoubleTapeFit (quadraticDoubleLiteralTensor z) q) :
    quadraticDoubleLiteralOutput z=q 5 :=
  quadratic_double_tape_fit_unpack h (5:Fin 6)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
