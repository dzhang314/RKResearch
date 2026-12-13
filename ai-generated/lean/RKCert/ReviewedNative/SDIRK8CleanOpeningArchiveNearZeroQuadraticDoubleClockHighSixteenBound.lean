module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockBandSixteen
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockCountdownBound
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTailAtomBounds
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The H16 tape is the original q16/q17 continuation of
the already bounded singleton q18. The tail consumes six
atom budget units; no higher tape entry is calculated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock
open IntegerPolyRootReplay (ZP)

private theorem double_high_two_tape_as_row (z : ℤ) :
    quadraticDoubleLiteralHighTwoTape z=
      quadraticDoubleTapeContinue (quadraticDoubleLiteralXWeights z) (quadraticDoubleLiteralYWeights z)
        1 [SymmetricSource.q17] quadraticDoubleLiteralHigh18Tape := by
  have q : SymmetricSource.q17=[quadraticDoubleHigh17First,quadraticDoubleHigh17Second] := rfl
  simp only [quadraticDoubleLiteralHighTwoTape,quadraticDoubleLiteralHigh17Tape,quadraticDoubleLiteralHigh18Tape,
    quadraticDoubleTapeContinue,q,quadraticDoubleTapeRow,Nat.reduceSub,pow_one,pow_zero,
    quadratic_double_tape_scale_one,quadratic_double_tape_sparse_atom]

private theorem double_high16_tape_as_two_rows (z : ℤ) :
    quadraticDoubleLiteralHigh16Tape z=
      quadraticDoubleTapeContinue (quadraticDoubleLiteralXWeights z) (quadraticDoubleLiteralYWeights z)
        2 [SymmetricSource.q16,SymmetricSource.q17] quadraticDoubleLiteralHigh18Tape := by
  simp only [quadraticDoubleLiteralHigh16Tape,double_high_two_tape_as_row,quadraticDoubleTapeContinue,Nat.reduceSub]

private theorem double_high16_two_rows_shape :
    quadraticDoublePrefixShape 2 [SymmetricSource.q16,SymmetricSource.q17] := by
  change SymmetricSource.q16.length≤3 ∧ SymmetricSource.q17.length≤2 ∧ True
  have h₁₆ : SymmetricSource.q16.length=3 := rfl
  have h₁₇ : SymmetricSource.q17.length=2 := rfl
  exact ⟨h₁₆.le,h₁₇.le,True.intro⟩

private theorem double_high16_two_rows_atoms (r : List ZP) (hr : r ∈ [SymmetricSource.q16,SymmetricSource.q17])
    (p : ZP) (hp : p ∈ r) :
    QuadraticDoubleTapeBound (quadraticDoubleTapeAtom p) ((2:ℕ)^77) := by
  have h : r=SymmetricSource.q16 ∨ r=SymmetricSource.q17 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hr
  rcases h with h|h
  · subst r
    exact quadratic_double_checked_atom_tape_bound (List.all_eq_true.mp quadratic_double_high16_band_guard p hp)
  · subst r
    exact quadratic_double_checked_atom_tape_bound (List.all_eq_true.mp quadratic_double_high17_band_guard p hp)

theorem quadratic_double_literal_high16_weighted_bound :
    QuadraticDoubleTapeBound (quadraticDoubleLiteralHigh16Tape 0) (6*((2:ℕ)^77*((2:ℕ)^8)^2)) := by
  let D : ℕ := (2:ℕ)^77
  let T : ℕ := (2:ℕ)^8
  obtain ⟨xw,yw⟩ := quadratic_double_zero_weight_mass
  have live : 2≤T := by norm_num [T]
  have hx : quadraticDoubleWeightMass (quadraticDoubleLiteralXWeights 0)≤T := by
    rw [xw]
    norm_num [T]
  have hy : quadraticDoubleWeightMass (quadraticDoubleLiteralYWeights 0)≤T := by
    rw [yw]
    norm_num [T]
  have k : (2:ℕ)-([SymmetricSource.q16,SymmetricSource.q17] : List (List ZP)).length=0 := rfl
  have h₁₈ : QuadraticDoubleTapeBound quadraticDoubleLiteralHigh18Tape
      (1*(D*T^(2-([SymmetricSource.q16,SymmetricSource.q17] : List (List ZP)).length))) := by
    rw [k,pow_zero,mul_one,one_mul]
    exact quadratic_double_high18_tape_input_le
  have h := quadratic_double_tape_continue_count_bound (quadraticDoubleLiteralXWeights 0)
    (quadraticDoubleLiteralYWeights 0) (T:=T) (D:=D) (N:=1) live hx hy 2
    [SymmetricSource.q16,SymmetricSource.q17] double_high16_two_rows_shape double_high16_two_rows_atoms
    quadraticDoubleLiteralHigh18Tape h₁₈
  have c : quadraticDoubleAtomCount [SymmetricSource.q16,SymmetricSource.q17]+1=6 := rfl
  rw [c,←double_high16_tape_as_two_rows 0] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
