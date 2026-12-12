module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalClockCarry
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0GateDerivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Pay exactly the cleared derivative scale B in the actual
terminal read. The derivative is of the original center-zero
cubic, and the H₀ sign/basis and both factors 12 and 1001 are kept. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
open Polynomial
open NormalizedTable (PointField)
open VerticalCenter0Model (centerZeroCubic centerZeroPoly actualH0 oriented_raw_gate_center_zero_derivative)
open VerticalCenter2Model (rawGatePoly orientedBase oriented_base_sqrt)
open VerticalCenter0MomentModel (momentPower read_momentPower)
open VerticalCenter0TerminalData
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.QuadraticAffine

variable {R : Type*} [CommRing R]

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:70 " ⊠ " => Packing.Expr.times

noncomputable def centerZeroTerminalB (x : R) : R :=
  12*((rawGatePoly (559:R) 0).derivative.eval x)*archiveRawNormalizedR x (559:R) 0 2

private def originalSlopeData : ZP :=
  [6*(357-147*559),84*(36*559-96),3*2352]

private def terminalScaleBExpr : Expr :=
  .coeff (12*1001) (momentPower 6 ⊠ .atom originalSlopeData ⊠
    (.atom actualH0.1 ⊞ .coeff 558 (.atom actualH0.2)) ⊠ terminalR2)

private theorem original_slope_read (x : R) :
    IntegerPolyRootReplay.eval originalSlopeData x=(centerZeroPoly (559:R)).derivative.eval x := by
  rw [centerZeroPoly,derivative_add,derivative_add,derivative_add,
    derivative_C_mul_X_pow,derivative_C_mul_X_sq,derivative_C_mul_X,derivative_C]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,add_zero]
  norm_num [originalSlopeData,IntegerPolyRootReplay.eval]
  ring

private theorem terminal_scaleB_expr_read (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    Packing.read x terminalScaleBExpr=centerZeroTerminalB x := by
  have orient : (f.comp orientedBase) (Zsqrtd.sqrtd:Base)=558 := by
    rw [RingHom.comp_apply,oriented_base_sqrt,map_ofNat]
  rw [centerZeroTerminalB,oriented_raw_gate_center_zero_derivative f x root]
  simp only [terminalScaleBExpr,Packing.read,read_momentPower,read_terminal_R2 f x root,
    original_slope_read,semRead,orient,Int.cast_mul,Int.cast_ofNat]
  ring

private theorem scaleB_check :
    equalCheck scaleBBase terminalScaleBExpr
      (terminalCarryRhs scaleBRemainder scaleBQuotient scaleBCarry)=true := by decide

theorem read_center_zero_terminal_B (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    centerZeroTerminalB x=IntegerPolyRootReplay.eval scaleBRemainder x :=
  (terminal_scaleB_expr_read f x root).symm.trans (read_terminal_carry f x root scaleB_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
