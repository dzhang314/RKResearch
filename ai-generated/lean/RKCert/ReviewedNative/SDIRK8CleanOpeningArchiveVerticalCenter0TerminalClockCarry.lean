module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalCertificateData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalFactorization
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0R3ResidueCarry
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0R2ResidueUnit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckExpr
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckExpr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact reflected twelve-slot clock carry for the literal
terminal deck. The generic horizontal gaps are reused with
their sign; the trace is the checked center-zero trace. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
open SmallProjectiveCubicCut ArchiveQ0 VerticalCenter0Deck VerticalCenter2Suffix
open NormalizedTable (PointField)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0Sparse (centerZeroGuard guard_cast)
open VerticalCenter0R2 VerticalCenter0R3
open VerticalCenter2Row0 (row0P2)
open VerticalCenter2Coefficients (prime_int_zero)
open VerticalCenter0TerminalData
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def terminalCarryRhs (r q carry : ZP) : Expr :=
  .plus (.atom r) (.plus (.times (.atom orientedMonic) (.atom q)) (.coeff 1031 (.atom carry)))

theorem read_terminal_carry (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) {B : ℕ} {e : Expr} {r q carry : ZP}
    (check : equalCheck B e (terminalCarryRhs r q carry)=true) :
    Packing.read x e=IntegerPolyRootReplay.eval r x := by
  have h : Packing.read x e=Packing.read x (terminalCarryRhs r q carry) :=
    eq_of_packed x check
  have z := oriented_center_zero_monic_root f x root
  have r' : Packing.read x (terminalCarryRhs r q carry)=IntegerPolyRootReplay.eval r x := by
    simp only [terminalCarryRhs,Packing.read,z,prime_int_zero f,zero_mul,add_zero]
  exact h.trans r'

def terminalX : Expr := .atom [0,1]
def terminalOne : Expr := .atom [1]
def terminalR2 : Expr := .atom expectedR2
def terminalR3 : Expr := .atom expectedR3

theorem read_terminal_X (x : R) : Packing.read x terminalX=x := by
  simp [terminalX,Packing.read,IntegerPolyRootReplay.eval]

theorem read_terminal_one (x : R) : Packing.read x terminalOne=1 := by
  simp [terminalOne,Packing.read,IntegerPolyRootReplay.eval]

theorem read_terminal_R2 (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    Packing.read x terminalR2=archiveRawNormalizedR x (559:R) 0 2 :=
  (actual_center_zero_r2_mod_cubic_of_check f x root 1073741824 r2Quotient r2Carry r2_read_check).symm

theorem read_terminal_R3 (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    Packing.read x terminalR3=archiveRawNormalizedR x (559:R) 0 3 :=
  (actual_center_zero_r3_mod_cubic f x root).symm

def terminalClockCut : Expr :=
  terminalX ⊠ (.coeff centerZeroGuard terminalR3 ⊞ .coeff (3-559) terminalR2)

private def clockAExpr : Expr := .atom [10-4*559,15*559-42,30,-6*(1+559)]
private def clockBExpr : Expr := .atom [-3*(10-4*559),-2*(15*559-42),-30]

private def clockY0 : Expr := terminalOne ⊟ .atom [0,1+559]
private def clockY1 : Expr := terminalOne ⊟ .atom [0,1+2*559]
private def clockY2 : Expr := terminalR2 ⊟ terminalClockCut

private def clockTraceExpr : Expr :=
  clockAExpr ⊠ terminalR2 ⊠ clockY0 ⊠ clockY1 ⊞
    clockY2 ⊠ (clockAExpr ⊠ (clockY0 ⊞ clockY1) ⊞ clockBExpr ⊠ clockY0 ⊠ clockY1)

private def terminalClockExpr : Expr :=
  (.coeff centerZeroGuard terminalR3 ⊞ .coeff (2-2*559) terminalR2) ⊠
    (.coeff centerZeroGuard terminalR3 ⊞ .coeff (2-3*559) terminalR2) ⊠ clockTraceExpr

private theorem read_clock_A (x : R) : Packing.read x clockAExpr=centerZeroClockA x (559:R) := by
  norm_num [clockAExpr,Packing.read,IntegerPolyRootReplay.eval,centerZeroClockA,
    archiveForwardP,archiveCleanForwardNumerator]
  ring

private theorem read_clock_B (x : R) : Packing.read x clockBExpr=centerZeroClockB x (559:R) := by
  norm_num [clockBExpr,Packing.read,IntegerPolyRootReplay.eval,centerZeroClockB]
  ring

theorem read_terminal_clock_cut (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    let r:=archiveRawNormalizedR x (559:R) 0
    Packing.read x terminalClockCut=(row0P2 x (559:R) (r 2) (r 3)).x := by
  simp only [terminalClockCut,Packing.read,read_terminal_X,read_terminal_R2 f x root,
    read_terminal_R3 f x root,guard_cast,row0P2,cut]
  norm_num
  ring

def shortTerminalClockProduct (x u r₂ r₃ : R) : R :=
  centerTwoShortClockFactors u r₂ r₃ 0*centerTwoShortClockFactors u r₂ r₃ 1*
    centerZeroShortClockTrace x u r₂ r₃

private theorem read_terminal_clock_expr (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    let r:=archiveRawNormalizedR x (559:R) 0
    Packing.read x terminalClockExpr=shortTerminalClockProduct x (559:R) (r 2) (r 3) := by
  dsimp only
  have cutRead := read_terminal_clock_cut f x root
  dsimp only at cutRead
  have ya : IntegerPolyRootReplay.eval [0,1+559] x=x*(1+559) := by
    norm_num [IntegerPolyRootReplay.eval]
  have yb : IntegerPolyRootReplay.eval [0,1+2*559] x=x*(1+2*559) := by
    norm_num [IntegerPolyRootReplay.eval]
  simp only [terminalClockExpr,clockTraceExpr,clockY0,clockY1,clockY2,ya,yb,
    Packing.read,read_terminal_one,read_terminal_R2 f x root,read_terminal_R3 f x root,
    guard_cast,read_clock_A,read_clock_B,cutRead]
  norm_num [shortTerminalClockProduct,centerTwoShortClockFactors,centerZeroShortClockTrace,row0P2,cut]
  ring

private theorem clock_check :
    equalCheck clockBase terminalClockExpr (terminalCarryRhs clockRemainder clockQuotient clockCarry)=true := by
  decide

theorem read_center_zero_terminal_clock (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    let r:=archiveRawNormalizedR x (559:R) 0
    shortTerminalClockProduct x (559:R) (r 2) (r 3)=IntegerPolyRootReplay.eval clockRemainder x :=
  (read_terminal_clock_expr f x root).symm.trans (read_terminal_carry f x root clock_check)

/-- The exact clock portion of the literal determinant. The
sign belongs to the factorization prefactor, not these gaps. -/
theorem literal_center_zero_terminal_clock_read (f : PointField→+*R) (x B N : R)
    (clean : (559:R)^2=1+2*559) (root : centerZeroCubic (559:R) x=0) :
    let p:=literalCenterZeroTerminalDeck x (559:R) B N
    centerTwoClockDelta (ordinaryPair p)*centerZeroClockTrace x (559:R) (ordinaryPair p)=
      N^3*x^3*(559:R)*IntegerPolyRootReplay.eval clockRemainder x := by
  let p:=literalCenterZeroTerminalDeck x (559:R) B N
  let r:=archiveRawNormalizedR x (559:R) 0
  let p₀ : Pair R:=⟨x*(1+559),1⟩
  let p₁ : Pair R:=⟨x*(1+2*559),1⟩
  let p₂:=row0P2 x (559:R) (N*r 2) (N*r 3)
  have rows : ordinaryPair p=(![p₀,p₁,p₂] : Fin 3→Pair R) := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨g₀,g₁,g₂,_⟩:=center_two_cleared_clock_reads x (559:R) N (r 2) (r 3) clean
  have d : centerTwoClockDelta (ordinaryPair p)=
      (x*559)*((N*x)*centerTwoShortClockFactors (559:R) (r 2) (r 3) 0)*
        ((N*x)*centerTwoShortClockFactors (559:R) (r 2) (r 3) 1) := by
    rw [rows]
    change centerTwoClockGap p₀ p₁*centerTwoClockGap p₀ p₂*centerTwoClockGap p₁ p₂=_
    rw [g₀,g₁,g₂]
  have t : centerZeroClockTrace x (559:R) (ordinaryPair p)=
      N*centerZeroShortClockTrace x (559:R) (r 2) (r 3) := by
    rw [rows]
    exact center_zero_cleared_clock_trace x (559:R) N (r 2) (r 3)
  change centerTwoClockDelta (ordinaryPair p)*centerZeroClockTrace x (559:R) (ordinaryPair p)=_
  rw [d,t,←read_center_zero_terminal_clock f x root]
  unfold shortTerminalClockProduct
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
