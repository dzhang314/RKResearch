module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ShortTerminalInputs
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FourthCorrectionPolars
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2WeightedW
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two marked pairs of the cleared deck are read only after
transport of the actual h₀/h₁. The fourth's six-wedge correction
has already been eliminated algebraically. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Row0 NormalizedTable
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.QuadraticAffine

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def diagE : Expr := .atom [0,1]
private def side2E : Expr := .atom [507,467,421]
private def side3E : Expr := .atom [760,667,731]
private def clearBE : Expr := .atom [734,780,874] ⊠ side2E
private def clearNE : Expr := .coeff 481 (diagE ⊠ diagE ⊠ .atom orientedWeightedWCoeffs)
private def gain0E : Expr := clearNE ⊠ side2E
private def gain1E : Expr := clearNE ⊠ side3E

private def c00E : Expr := .atom [81,894,637]
private def c01E : Expr := .atom [529,852,556]
private def c10E : Expr := .atom [717,96,753]
private def c11E : Expr := .atom [121,280,737]

private def clearedTwoX : Expr :=
  .coeff (rearGuard (559:ℤ)) (diagE ⊠ gain1E) ⊞ .coeff (3-559) (diagE ⊠ gain0E)

private def clearedFourZ : Expr := gain0E ⊠ c00E ⊞ gain1E ⊠ c10E
private def clearedFourY : Expr := gain0E ⊠ c01E ⊞ gain1E ⊠ c11E
private def shortCorrE : Expr := .coeff 8 (diagE ⊠ (side2E ⊠ c00E ⊞ side3E ⊠ c10E))
private def clearedFourX : Expr :=
  (.atom [1,-3] ⊠ clearedFourZ) ⊟ (diagE ⊠ diagE ⊠ clearedFourY) ⊟ (clearBE ⊠ shortCorrE)

private theorem two_x_check : checkLiteralClockCarry clearedTwoX 8 [127,96,416]=true := by decide
private theorem two_z_check : checkLiteralClockCarry gain0E 8 [772,481,178]=true := by decide
private theorem four_x_check : checkLiteralClockCarry clearedFourX 8 [176,83,296]=true := by decide
private theorem four_z_check : checkLiteralClockCarry clearedFourZ 8 [421,204,194]=true := by decide

variable {R : Type*} [CommRing R]

private theorem diag_read (x : R) : Packing.read x diagE=x := by
  simp [diagE,Packing.read,IntegerPolyRootReplay.eval]

theorem literal_cleared_marked_pair_reads (f : PointField→+*R) (x : R)
    (clean : (559:R)^2=1+2*559) (root : centerTwoCubic (559:R) x=0) :
    let r:=archiveRawNormalizedR x (559:R) (2:R)
    let H:=semRead (f.comp orientedBase) x actualH2
    let B:=H*r 2
    let N:=481*x^2*orientedWeightedW f x
    let p:=literalClearedTerminalDeck x (559:R) B N
    p 2=⟨IntegerPolyRootReplay.eval [127,96,416] x,IntegerPolyRootReplay.eval [772,481,178] x⟩ ∧
    p 4=⟨IntegerPolyRootReplay.eval [176,83,296] x,IntegerPolyRootReplay.eval [421,204,194] x⟩ := by
  let r:=archiveRawNormalizedR x (559:R) (2:R)
  let c:=normalized x (559:R) (2:R)
  let H:=semRead (f.comp orientedBase) x actualH2
  let B:=H*r 2
  let N:=481*x^2*orientedWeightedW f x
  let p:=literalClearedTerminalDeck x (559:R) B N
  have r₂ : Packing.read x side2E=r 2 := (literal_clock_raw_R23 f x root).1.symm
  have r₃ : Packing.read x side3E=r 3 := (literal_clock_raw_R23 f x root).2.symm
  have rb : Packing.read x clearBE=B := by
    change IntegerPolyRootReplay.eval [734,780,874] x*Packing.read x side2E=_
    rw [r₂,←literal_h2_short_read f x root]
  have rn : Packing.read x clearNE=N := by
    change ((481:ℤ):R)*(Packing.read x diagE*Packing.read x diagE*
      IntegerPolyRootReplay.eval orientedWeightedWCoeffs x)=_
    rw [Int.cast_ofNat,diag_read,←oriented_weighted_W_read f x clean root]
    unfold N
    ring
  have n₀ : Packing.read x gain0E=N*r 2 := by
    change Packing.read x clearNE*Packing.read x side2E=_
    rw [rn,r₂]
  have n₁ : Packing.read x gain1E=N*r 3 := by
    change Packing.read x clearNE*Packing.read x side3E=_
    rw [rn,r₃]
  obtain ⟨a₀,b₀,a₁,b₁⟩:=literal_ab_columns_short_read f x root
  have ea₀ : Packing.read x c00E=(c 0).a := a₀.symm
  have eb₀ : Packing.read x c01E=(c 0).b := b₀.symm
  have ea₁ : Packing.read x c10E=(c 1).a := a₁.symm
  have eb₁ : Packing.read x c11E=(c 1).b := b₁.symm
  have guard : ((rearGuard (R:=ℤ) 559):R)=rearGuard (559:R) := by
    norm_num [rearGuard]
  have p2x : Packing.read x clearedTwoX=(p 2).x := by
    change ((rearGuard (R:=ℤ) 559):R)*(Packing.read x diagE*Packing.read x gain1E)+
      ((3-559:ℤ):R)*(Packing.read x diagE*Packing.read x gain0E)=(row0P2 x (559:R) (N*r 2) (N*r 3)).x
    rw [guard,diag_read,n₀,n₁]
    simp only [Int.cast_sub,Int.cast_ofNat,row0P2,cut]
    ring
  have p2z : Packing.read x gain0E=(p 2).z := n₀
  let Z:=N*r 2*(c 0).a+N*r 3*(c 1).a
  let Yc:=N*r 2*(c 0).b+N*r 3*(c 1).b
  have ez : Packing.read x clearedFourZ=Z := by
    change Packing.read x gain0E*Packing.read x c00E+Packing.read x gain1E*Packing.read x c10E=_
    rw [n₀,n₁,ea₀,ea₁]
  have ey : Packing.read x clearedFourY=Yc := by
    change Packing.read x gain0E*Packing.read x c01E+Packing.read x gain1E*Packing.read x c11E=_
    rw [n₀,n₁,eb₀,eb₁]
  obtain ⟨z₀,z₁⟩:=VerticalCenter2Cross.exact_clean_raw_R01_zero_on_cubic (559:R) x clean root
  have ecorr : Packing.read x shortCorrE=fourthCorrection x (559:R) 2 (r 2) (r 3) := by
    change ((8:ℤ):R)*(Packing.read x diagE*(Packing.read x side2E*Packing.read x c00E+
      Packing.read x side3E*Packing.read x c10E))=_
    rw [Int.cast_ofNat,diag_read,r₂,r₃,ea₀,ea₁,fourth_correction_literal_entries x 559 z₀ z₁]
    ring
  have p4x : Packing.read x clearedFourX=(p 4).x := by
    change IntegerPolyRootReplay.eval [1,-3] x*Packing.read x clearedFourZ-
      Packing.read x diagE*Packing.read x diagE*Packing.read x clearedFourY-
        Packing.read x clearBE*Packing.read x shortCorrE=
      (1-3*x)*Z-x^2*Yc-B*fourthCorrection x (559:R) 2 (r 2) (r 3)
    rw [ez,ey,diag_read,rb,ecorr]
    simp only [IntegerPolyRootReplay.eval,Int.cast_one,Int.cast_neg,Int.cast_ofNat,mul_zero,add_zero]
    ring
  have p4z : Packing.read x clearedFourZ=(p 4).z := ez
  change p 2=_ ∧ p 4=_
  constructor
  · apply row_pair_eq
    · exact p2x.symm.trans (read_checked_literal_clock f x root two_x_check)
    · exact p2z.symm.trans (read_checked_literal_clock f x root two_z_check)
  · apply row_pair_eq
    · exact p4x.symm.trans (read_checked_literal_clock f x root four_x_check)
    · exact p4z.symm.trans (read_checked_literal_clock f x root four_z_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
