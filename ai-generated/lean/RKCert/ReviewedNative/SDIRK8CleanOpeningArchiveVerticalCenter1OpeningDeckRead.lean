module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OpeningWordRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Literal opening pairs for the actual center-one reduced deck.
The third numerator uses the stock undo at slot 1, with no choice
of pivot and no use of the fourth cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Suffix (ordinaryPair)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOneOrdinaryOpeningPairs (E : Fin 3→Expr) : Fin 3→Pair Expr :=
  ![⟨.coeff 560 centerOneMiddleX,centerOneMiddleOne⟩,
    ⟨.coeff 1119 centerOneMiddleX,centerOneMiddleOne⟩,
    ⟨centerOneMiddleX ⊠
        (.coeff centerOneMiddleGuard (E 1) ⊟ .coeff 556 (E 0)),E 0⟩]

variable {R : Type*} [CommRing R]

private theorem opening_x_read (g : R) : Packing.read g centerOneMiddleX=g := by
  simp [centerOneMiddleX,Packing.read,IntegerPolyRootReplay.eval]

private theorem opening_one_read (g : R) : Packing.read g centerOneMiddleOne=1 := by
  simp [centerOneMiddleOne,Packing.read,IntegerPolyRootReplay.eval]

private theorem opening_guard_cast : (centerOneMiddleGuard:R)=rearGuard (559:R) := by
  simp only [centerOneMiddleGuard,rearGuard,Int.cast_pow,Int.cast_mul,Int.cast_sub,
    Int.cast_one,Int.cast_ofNat]

omit [CommRing R] in
private theorem opening_pair_ext (a b : Pair R) (h : a.x=b.x) (k : a.z=b.z) : a=b := by
  cases a
  cases b
  simp_all

/-- Use only the first two cofactor reads. In particular, the
ordinary opening deck does not require any cofactor to be a unit. -/
theorem actual_center_one_opening_pairs_of_reads (g : R) (E : Fin 3→Expr)
    (r0 : archiveRawNormalizedR g (559:R) (1:R) 0=Packing.read g (E 0))
    (r1 : archiveRawNormalizedR g (559:R) (1:R) 1=Packing.read g (E 1)) :
    CenterOneOpeningPairFits g (archiveRawReducedDeck g (559:R) (1:R))
      (centerOneOrdinaryOpeningPairs E) := by
  let r:=archiveRawNormalizedR g (559:R) (1:R)
  have hr0 : r 0=Packing.read g (E 0) := r0
  have hr1 : r 1=Packing.read g (E 1) := r1
  intro i
  apply opening_pair_ext
  · fin_cases i
    · change g*(1+559)=Packing.read g (.coeff 560 centerOneMiddleX)
      simp only [Packing.read,opening_x_read,Int.cast_ofNat]
      ring
    · change g*(1+2*559)=Packing.read g (.coeff 1119 centerOneMiddleX)
      simp only [Packing.read,opening_x_read,Int.cast_ofNat]
      ring
    · change g*rearGuard (559:R)*r 1+cut g (559:R)*r 0=
        Packing.read g (centerOneMiddleX ⊠
          (.coeff centerOneMiddleGuard (E 1) ⊟ .coeff 556 (E 0)))
      rw [hr0,hr1]
      simp only [Packing.read,opening_x_read,opening_guard_cast,cut,Int.cast_ofNat]
      ring
  · fin_cases i
    · exact (opening_one_read g).symm
    · exact (opening_one_read g).symm
    · exact hr0

theorem actual_center_one_opening_pairs_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) :
    CenterOneOpeningPairFits g (archiveRawReducedDeck g (559:R) (1:R))
      (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C)) :=
  actual_center_one_opening_pairs_of_reads g (centerOneCompactRawThree C)
    (actual_center_one_compact_raw_three_of_fit g C fit 0)
    (actual_center_one_compact_raw_three_of_fit g C fit 1)

/-- The other appearance of the same zeroth cofactor in the stock
ordinary nodal rows is the denominator of the literal fifth pair. -/
theorem actual_center_one_fifth_z_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) :
    (archiveRawReducedDeck g (559:R) (1:R) 5).z=
      Packing.read g (centerOneCompactRawThree C 0) := by
  change archiveRawNormalizedR g (559:R) (1:R) 0=_
  exact actual_center_one_compact_raw_three_of_fit g C fit 0

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
