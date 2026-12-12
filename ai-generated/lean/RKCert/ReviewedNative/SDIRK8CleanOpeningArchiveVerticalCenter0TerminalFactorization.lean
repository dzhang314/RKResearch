module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalBareWord
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalClockFactor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualTerminalExtract
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Factor the literal cleared terminal determinant, not a
surrogate row system. All three row factors use one shared bare
word, and the residual clock uses y² with the checked gap sign.
No value, nonzero claim, or finite arithmetic is introduced. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut ArchiveQ0 VerticalCenter2Suffix

variable {R : Type*} [CommRing R]

theorem center_zero_divided_rear_brackets (q y E O : R) :
    archiveDividedBE 0 q y E O= -4*(3*O+(3*q-y)*E) ∧
    archiveDividedZE 0 q y E O=y^2*(-4*(3*O+(3*q-y)*E)) := by
  have beta : archiveBeta (0:R)=1 := by unfold archiveBeta; ring
  have F : archiveFeed (0:R)=-2 := by rw [archiveFeed,beta]; ring
  have t₀ : archiveSignedCoefficients (0:R) 0=0 := by
    change 2*(3*0-2)*(1+0)-2*archiveFeed (0:R)=0
    rw [F]
    ring
  have t₁ : archiveSignedCoefficients (0:R) 1=0 := by
    change -2*(3*0-2)*(2+0)+4*archiveFeed (0:R)=0
    rw [F]
    ring
  have t₂ : archiveSignedCoefficients (0:R) 2= -2 := by
    change 2*(3*0-2)-archiveFeed (0:R)= -2
    rw [F]
    ring
  have D : archiveRearD (0:R) q y=4*(3*q-y) := by
    simp only [archiveRearD,beta,F,t₁,t₂]
    ring
  have T : archiveRearT (0:R) q y= -2*y^2 := by
    simp only [archiveRearT,t₀,t₁,t₂,zero_mul,zero_add]
  have P : archiveRearPWithoutBeta (0:R) q y=4*y^2*(3*q-y) := by
    simp only [archiveRearPWithoutBeta,t₀,t₁,t₂]
    ring
  constructor
  · rw [archiveDividedBE,beta,F,D]
    ring
  · rw [archiveDividedZE,T,P]
    ring

theorem center_zero_ordinary_terminal_row (g u ε d : R) (p : Fin 6→Pair R) (i j : Fin 3) :
    factoredOrdinaryRow 0 0 g 0 (archiveCleanForwardNumerator u) ε p d i j=
      (16*d*centerZeroFullBare g p)*centerZeroClockRow g u ε (ordinaryPair p i) j := by
  let x:=ordinaryPair p i
  let q:=g*x.z
  let y:=x.z-x.x
  let F:=finishWord p i (readSuffix g p (signedArchiveFlow g (0:R) []))
  let H:=finishWord p i (readSuffix g p (signedArchiveFlow g (0:R) [none]))
  let N:=factoredNodal 0 0 g (0:R) p d i
  have n : N=⟨0,-(d*F),-x.z*d*H⟩ := by
    simp only [N,factoredNodal,F,H,x,zero_mul,neg_zero,zero_sub]
  obtain ⟨be,ze⟩:=center_zero_divided_rear_brackets q y (-(d*F)) (-x.z*d*H)
  have norm : -4*(3*(-x.z*d*H)+(3*q-y)*(-(d*F)))=16*d*centerZeroFullBare g p := calc
    _=4*d*centerZeroTerminal g p i := by
      change _=4*d*((3*g*x.z-y)*F+3*x.z*H)
      dsimp only [q]
      ring
    _=_ := by rw [center_zero_terminal_full_bare]; ring
  have b : archiveCenterBE 0 0 q y N=16*d*centerZeroFullBare g p := by
    rw [n]
    simp only [archiveCenterBE,zero_mul,zero_add,be,norm]
  have z : archiveCenterZE 0 0 q y N=y^2*(16*d*centerZeroFullBare g p) := by
    rw [n]
    simp only [archiveCenterZE,zero_mul,zero_add,ze,norm]
  change (![archiveForwardP (archiveCleanForwardNumerator u) x.x q*archiveCenterBE 0 0 q y N,
    ε*q*archiveCenterZE 0 0 q y N,ε*y*archiveCenterZE 0 0 q y N] : Fin 3→R) j=_
  rw [b,z]
  simp only [centerZeroClockRow]
  dsimp only [x,q,y]
  fin_cases j <;> simp <;> ring

theorem center_zero_terminal_det_factor (g u ε d : R) (p : Fin 6→Pair R) :
    incidenceDet (factoredOrdinaryRow 0 0 g 0 (archiveCleanForwardNumerator u) ε p d)=
      -((16*d)^3)*centerZeroFullBare g p^3*ε^2*g*
        centerTwoClockDelta (ordinaryPair p)*centerZeroClockTrace g u (ordinaryPair p) := by
  let W:=16*d*centerZeroFullBare g p
  have rows : factoredOrdinaryRow 0 0 g 0 (archiveCleanForwardNumerator u) ε p d=
      fun i j=>W*centerZeroClockRow g u ε (ordinaryPair p i) j := by
    funext i j
    exact center_zero_ordinary_terminal_row g u ε d p i j
  rw [rows,incidenceDet_row_scale,center_zero_clock_det_factor]
  dsimp only [W]
  ring

/-- Exactly the terminal definition occurring in the physical
zero-transport theorem. No repacking or representative change. -/
theorem literal_center_zero_terminal_det_factor (x U B N : R) :
    let p:=literalCenterZeroTerminalDeck x U B N
    let d:=2*x*archiveRawNormalizedR x U (0:R) 2
    literalCenterZeroTerminalDet x U B N=
      -((16*d)^3)*centerZeroFullBare x p^3*(2+4*U)^2*x*
        centerTwoClockDelta (ordinaryPair p)*centerZeroClockTrace x U (ordinaryPair p) :=
  center_zero_terminal_det_factor x U (2+4*U) (2*x*archiveRawNormalizedR x U (0:R) 2)
    (literalCenterZeroTerminalDeck x U B N)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
