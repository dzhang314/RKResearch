module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FactoredRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! At the literal residue center, each ordinary row has one common
terminal scalar. Its remaining clock determinant is a homogeneous
Vandermonde times a linear trace. All identities are over rings. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
open SmallProjectiveCubicCut ArchiveQ0
open VerticalCenter2Row0

variable {R : Type*} [CommRing R]

theorem center_two_divided_rear_brackets (q y E O : R) :
    archiveDividedBE 2 q y E O=48*(O-(y-q)*E) ∧
    archiveDividedZE 2 q y E O=q^2*(48*(O-(y-q)*E)) := by
  have β : archiveBeta (2:R)=1 := by unfold archiveBeta; ring
  have F : archiveFeed (2:R)=8 := by rw [archiveFeed,β]; ring
  have t₀ : archiveSignedCoefficients (2:R) 0=8 := by
    change 2*(3*2-2)*(1+2)-2*archiveFeed (2:R)=8
    rw [F]
    ring
  have t₁ : archiveSignedCoefficients (2:R) 1=0 := by
    change -2*(3*2-2)*(2+2)+4*archiveFeed (2:R)=0
    rw [F]
    ring
  have t₂ : archiveSignedCoefficients (2:R) 2=0 := by
    change 2*(3*2-2)-archiveFeed (2:R)=0
    rw [F]
    ring
  have D : archiveRearD (2:R) q y=48*(y-q) := by
    simp only [archiveRearD,β,F,t₁,t₂]
    ring
  have T : archiveRearT (2:R) q y=8*q^2 := by
    simp only [archiveRearT,t₀,t₁,t₂,zero_mul,add_zero]
  have P : archiveRearPWithoutBeta (2:R) q y=48*q^2*(y-q) := by
    simp only [archiveRearPWithoutBeta,t₀,t₁,t₂]
    ring
  constructor
  · rw [archiveDividedBE,β,F,D]
    ring
  · rw [archiveDividedZE,T,P]
    ring

def centerTwoTerminal (g : R) (p : Fin 6→Pair R) (i : Fin 3) : R :=
  let x:=ordinaryPair p i
  let F:=finishWord p i (readSuffix g p (signedArchiveFlow g (2:R) []))
  let H:=finishWord p i (readSuffix g p (signedArchiveFlow g (2:R) [none]))
  (x.z-x.x-g*x.z)*F-x.z*H

def centerTwoClockRow (g u ε : R) (x : Pair R) : Fin 3→R :=
  let q:=g*x.z
  ![archiveForwardP (archiveCleanForwardNumerator u) x.x q,ε*q^3,ε*(x.z-x.x)*q^2]

theorem center_two_ordinary_zero_row_factor (g u ε d : R) (p : Fin 6→Pair R) (i j : Fin 3) :
    factoredOrdinaryRow 2 0 g 2 (archiveCleanForwardNumerator u) ε p d i j=
      (48*d*centerTwoTerminal g p i)*centerTwoClockRow g u ε (ordinaryPair p i) j := by
  let x:=ordinaryPair p i
  let q:=g*x.z
  let y:=x.z-x.x
  let F:=finishWord p i (readSuffix g p (signedArchiveFlow g (2:R) []))
  let H:=finishWord p i (readSuffix g p (signedArchiveFlow g (2:R) [none]))
  let N:=factoredNodal 2 0 g (2:R) p d i
  have n : N=⟨0,-(d*F),-x.z*d*H⟩ := by
    simp only [N,factoredNodal,F,H,x,zero_mul,neg_zero,zero_sub]
  obtain ⟨be,ze⟩:=center_two_divided_rear_brackets q y (-(d*F)) (-x.z*d*H)
  have norm : 48*(-x.z*d*H-(y-q)*(-(d*F)))=48*d*centerTwoTerminal g p i := by
    change 48*(-x.z*d*H-(y-q)*(-(d*F)))=48*d*((y-q)*F-x.z*H)
    ring
  have b : archiveCenterBE 2 2 q y N=48*d*centerTwoTerminal g p i := by
    rw [n]
    simp only [archiveCenterBE,zero_mul,zero_add,be,norm]
  have z : archiveCenterZE 2 2 q y N=q^2*(48*d*centerTwoTerminal g p i) := by
    rw [n]
    simp only [archiveCenterZE,zero_mul,zero_add,ze,norm]
  change (![archiveForwardP (archiveCleanForwardNumerator u) x.x q*archiveCenterBE 2 2 q y N,
    ε*q*archiveCenterZE 2 2 q y N,ε*y*archiveCenterZE 2 2 q y N] : Fin 3→R) j=_
  rw [b,z]
  simp only [centerTwoClockRow]
  dsimp only [x,q,y]
  fin_cases j <;> simp <;> ring

/-- Increasing row-index orientation, which is the negative of
clockWedge in each of the three pair positions. -/
def centerTwoClockGap (x y : Pair R) : R := y.x*x.z-x.x*y.z

def centerTwoClockDelta (p : Fin 3→Pair R) : R :=
  centerTwoClockGap (p 0) (p 1)*centerTwoClockGap (p 0) (p 2)*centerTwoClockGap (p 1) (p 2)

def centerTwoClockTrace (g u : R) (p : Fin 3→Pair R) : R :=
  (10-4*u)*((p 0).x*(p 1).z*(p 2).z+(p 0).z*(p 1).x*(p 2).z+
    (p 0).z*(p 1).z*(p 2).x)+(15*u-42)*g*(p 0).z*(p 1).z*(p 2).z

/-- The sign is paid for the actual order of columns P,q³,yq². -/
theorem center_two_clock_det_factor (g u ε : R) (p : Fin 3→Pair R) :
    incidenceDet (fun i=>centerTwoClockRow g u ε (p i))=
      -(ε^2*g^5)*centerTwoClockDelta p*centerTwoClockTrace g u p := by
  simp [incidenceDet,centerTwoClockRow,archiveForwardP,archiveCleanForwardNumerator,
    centerTwoClockDelta,centerTwoClockGap,centerTwoClockTrace]
  ring

theorem center_two_terminal_det_factor (g u ε d : R) (p : Fin 6→Pair R) :
    incidenceDet (factoredOrdinaryRow 2 0 g 2 (archiveCleanForwardNumerator u) ε p d)=
      -((48*d)^3)*ε^2*g^5*(centerTwoTerminal g p 0*centerTwoTerminal g p 1*centerTwoTerminal g p 2)*
        centerTwoClockDelta (ordinaryPair p)*centerTwoClockTrace g u (ordinaryPair p) := by
  let W (i : Fin 3):=48*d*centerTwoTerminal g p i
  have rows : factoredOrdinaryRow 2 0 g 2 (archiveCleanForwardNumerator u) ε p d=
      fun i j=>W i*centerTwoClockRow g u ε (ordinaryPair p i) j := by
    funext i j
    exact center_two_ordinary_zero_row_factor g u ε d p i j
  rw [rows,incidenceDet_row_scale,center_two_clock_det_factor]
  dsimp only [W]
  ring

/-- The three nontrivial clock factors take only the two paid
side-cofactor values as input. No division or inverse is used. -/
def centerTwoShortClockFactors (u r₂ r₃ : R) : Fin 3→R :=
  ![rearGuard u*r₃+(2-2*u)*r₂,
    rearGuard u*r₃+(2-3*u)*r₂,(10-4*u)*rearGuard u*r₃-u*r₂]

theorem center_two_cleared_clock_reads (g u N r₂ r₃ : R) (clean : u^2=1+2*u) :
    let p₀ : Pair R:=⟨g*(1+u),1⟩
    let p₁ : Pair R:=⟨g*(1+2*u),1⟩
    let p₂:=row0P2 g u (N*r₂) (N*r₃)
    centerTwoClockGap p₀ p₁=g*u ∧
      centerTwoClockGap p₀ p₂=(N*g)*centerTwoShortClockFactors u r₂ r₃ 0 ∧
      centerTwoClockGap p₁ p₂=(N*g)*centerTwoShortClockFactors u r₂ r₃ 1 ∧
      centerTwoClockTrace g u (![p₀,p₁,p₂] : Fin 3→Pair R)=
        (N*g)*centerTwoShortClockFactors u r₂ r₃ 2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp only [centerTwoClockGap]
    ring
  · simp [centerTwoClockGap,row0P2,cut,centerTwoShortClockFactors]
    ring
  · simp [centerTwoClockGap,row0P2,cut,centerTwoShortClockFactors]
    ring
  · simp [centerTwoClockTrace,row0P2,cut,centerTwoShortClockFactors]
    linear_combination (-8*N*g*r₂)*clean

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
