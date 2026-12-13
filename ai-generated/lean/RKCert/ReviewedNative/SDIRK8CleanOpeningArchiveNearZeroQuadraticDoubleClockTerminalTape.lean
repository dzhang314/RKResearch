module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockBandSixteen

@[expose] public section

/-! The remaining countdown is one checked continuation.
To bind a final sample, only its four signed coordinates at
time five are compared. No terminal closure is made here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock

def quadraticDoubleLiteralTerminalTape (z : ℤ) : QuadraticDoubleTimeTape :=
  quadraticDoubleTapeContinue (quadraticDoubleLiteralXWeights z) (quadraticDoubleLiteralYWeights z)
    18 (SymmetricSource.coefficients.take 16) (quadraticDoubleLiteralHigh16Tape z)

theorem quadratic_double_literal_terminal_tape_fit (z : ℤ) :
    QuadraticDoubleTapeFit (quadraticDoubleLiteralTensor z) (quadraticDoubleLiteralTerminalTape z) := by
  rw [quadratic_double_literal_tensor_from_high16_tape,quadraticDoubleLiteralTerminalTape]
  exact quadratic_double_tape_continue_fit (quadraticDoubleLiteralXWeights z) (quadraticDoubleLiteralYWeights z)
    18 (SymmetricSource.coefficients.take 16) (quadratic_double_tape_fit_model (quadraticDoubleLiteralHigh16Tape z))

theorem quadratic_double_literal_terminal_output (z : ℤ) :
    quadraticDoubleLiteralOutput z=quadraticDoubleLiteralTerminalTape z (5:Fin 6) :=
  quadratic_double_literal_output_of_tape_fit z _ (quadratic_double_literal_terminal_tape_fit z)

structure QuadraticDoubleTimeFiveFit (z : ℤ) (p : QuadraticDoubleZ4) : Prop where
  r : (quadraticDoubleLiteralTerminalTape z (5:Fin 6)).r=p.r
  s : (quadraticDoubleLiteralTerminalTape z (5:Fin 6)).s=p.s
  t : (quadraticDoubleLiteralTerminalTape z (5:Fin 6)).t=p.t
  v : (quadraticDoubleLiteralTerminalTape z (5:Fin 6)).v=p.v

private theorem double_time_five_ext (p q : QuadraticDoubleZ4)
    (h₀ : p.r=q.r) (h₁ : p.s=q.s) (h₂ : p.t=q.t) (h₃ : p.v=q.v) : p=q := by
  cases p with
  | mk r s t v =>
    cases q with
    | mk r' s' t' v' =>
      change r=r' at h₀
      change s=s' at h₁
      change t=t' at h₂
      change v=v' at h₃
      cases h₀
      cases h₁
      cases h₂
      cases h₃
      rfl

theorem quadratic_double_literal_output_of_time_five (z : ℤ) (p : QuadraticDoubleZ4)
    (fit : QuadraticDoubleTimeFiveFit z p) :
    quadraticDoubleLiteralOutput z=p :=
  (quadratic_double_literal_terminal_output z).trans (double_time_five_ext _ _ fit.r fit.s fit.t fit.v)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
