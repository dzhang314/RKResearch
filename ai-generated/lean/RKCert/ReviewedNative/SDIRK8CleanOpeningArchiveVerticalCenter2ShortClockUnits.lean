module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2TerminalClockFactor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only the three short clock factors are read. The single inverse
check uses the already verified R₂/R₃ values and the literal cubic,
not an independently supplied cofactor or determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Suffix NormalizedTable
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:70 " ⊠ " => Packing.Expr.times

private def shortR₂ : ZP := [507,467,421]
private def shortR₃ : ZP := [760,667,731]
private def clockGuard : ℤ := rearGuard (559:ℤ)

private def shortClockE : Fin 3→Expr :=
  ![.coeff clockGuard (.atom shortR₃) ⊞ .coeff (2-2*559) (.atom shortR₂),
    .coeff clockGuard (.atom shortR₃) ⊞ .coeff (2-3*559) (.atom shortR₂),
    .coeff ((10-4*559)*clockGuard) (.atom shortR₃) ⊞ .coeff (-559) (.atom shortR₂)]

private def shortProductE : Expr :=
  shortClockE 0 ⊠ shortClockE 1 ⊠ shortClockE 2

private def shortClockInverse : ZP := [807,777,351]

private theorem shortClock_check :
    checkLiteralClockCarry (.atom shortClockInverse ⊠ shortProductE) 8 [1]=true := by decide

variable {R : Type*} [CommRing R]

private theorem read_short_clock_E (f : PointField→+*R) (a : R)
    (root : centerTwoCubic (559:R) a=0) (i : Fin 3) :
    let r:=archiveRawNormalizedR a (559:R) (2:R)
    Packing.read a (shortClockE i)=centerTwoShortClockFactors (559:R) (r 2) (r 3) i := by
  let r:=archiveRawNormalizedR a (559:R) (2:R)
  have h₂ : r 2=IntegerPolyRootReplay.eval shortR₂ a := (literal_clock_raw_R23 f a root).1
  have h₃ : r 3=IntegerPolyRootReplay.eval shortR₃ a := (literal_clock_raw_R23 f a root).2
  have bg : (clockGuard:R)=rearGuard (559:R) := by
    simp only [clockGuard,rearGuard,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat,Int.cast_one]
  change Packing.read a (shortClockE i)=centerTwoShortClockFactors (559:R) (r 2) (r 3) i
  fin_cases i
  · change (clockGuard:R)*IntegerPolyRootReplay.eval shortR₃ a+
      ((2-2*559:ℤ):R)*IntegerPolyRootReplay.eval shortR₂ a=
      rearGuard (559:R)*r 3+(2-2*559)*r 2
    simp only [bg,h₂,h₃,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  · change (clockGuard:R)*IntegerPolyRootReplay.eval shortR₃ a+
      ((2-3*559:ℤ):R)*IntegerPolyRootReplay.eval shortR₂ a=
      rearGuard (559:R)*r 3+(2-3*559)*r 2
    simp only [bg,h₂,h₃,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  · change (((10-4*559)*clockGuard:ℤ):R)*IntegerPolyRootReplay.eval shortR₃ a+
      ((-559:ℤ):R)*IntegerPolyRootReplay.eval shortR₂ a=
      (10-4*559)*rearGuard (559:R)*r 3-559*r 2
    simp only [bg,h₂,h₃,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    ring

/-- A single exact inverse of the product, interpreted at the actual
literal oriented cubic root. -/
theorem oriented_short_clock_product_unit (f : PointField→+*R) (a : R)
    (root : centerTwoCubic (559:R) a=0) :
    let r:=archiveRawNormalizedR a (559:R) (2:R)
    let o:=centerTwoShortClockFactors (559:R) (r 2) (r 3)
    IsUnit (o 0*o 1*o 2) := by
  let r:=archiveRawNormalizedR a (559:R) (2:R)
  let o:=centerTwoShortClockFactors (559:R) (r 2) (r 3)
  have read (i : Fin 3) : Packing.read a (shortClockE i)=o i :=
    read_short_clock_E f a root i
  have product : Packing.read a shortProductE=o 0*o 1*o 2 := by
    change Packing.read a (shortClockE 0)*Packing.read a (shortClockE 1)*Packing.read a (shortClockE 2)=_
    rw [read 0,read 1,read 2]
  have paid:=read_checked_literal_clock f a root shortClock_check
  change IntegerPolyRootReplay.eval shortClockInverse a*Packing.read a shortProductE=
    IntegerPolyRootReplay.eval [1] a at paid
  rw [product] at paid
  change IsUnit (o 0*o 1*o 2)
  refine isUnit_iff_exists_inv'.mpr ⟨IntegerPolyRootReplay.eval shortClockInverse a,?_⟩
  simpa only [IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero] using paid

/-- All three individual gap/trace factors of the cleared
clock determinant are units. The terminal factors stay separate. -/
theorem oriented_short_clock_factors_unit (f : PointField→+*R) (a : R)
    (root : centerTwoCubic (559:R) a=0) :
    let r:=archiveRawNormalizedR a (559:R) (2:R)
    ∀ i, IsUnit (centerTwoShortClockFactors (559:R) (r 2) (r 3) i) := by
  let r:=archiveRawNormalizedR a (559:R) (2:R)
  let o:=centerTwoShortClockFactors (559:R) (r 2) (r 3)
  have prod : IsUnit (o 0*o 1*o 2) := oriented_short_clock_product_unit f a root
  have t:=IsUnit.mul_iff.mp prod
  have v:=IsUnit.mul_iff.mp t.1
  change ∀ i : Fin 3, IsUnit (o i)
  intro i
  fin_cases i
  · exact v.1
  · exact v.2
  · exact t.2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
