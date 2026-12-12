module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualFixedThirdRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ProjectedCubicShift
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualHeadDeterminant
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualHeadDeterminant
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FrozenDiagonalPole

@[expose] public section

/-! Transfer the compact signed third-head formula to the
already audited actual residue equation. There is no residue
polynomial computation or assertion of a unit in this layer. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn)
open VerticalCenter0Head (zeroE13)
open VerticalCenter0TwoJet VerticalCenter0Model SegreProjectedHead
open VerticalCenter2Model (rawGate rawGatePoly)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def actualThirdHeadB (a u r s : R) : Segre.Col R :=
  let K:=subKernel (scaleKernel r (J a u)) (scaleKernel s (W a u))
  Y a K zeroE13

def actualThirdHeadE (a u r s : R) : Segre.Col R :=
  let K:=subKernel (scaleKernel r (J a u)) (scaleKernel s (W a u))
  centerZeroThirdDirection a (Y a K (positiveRightWedge 0 3)) (Y a K (positiveRightWedge 1 2))
    (Y a K (positiveRightWedge 0 2)) (negativeBoundaryPolar a K)

theorem center_zero_fixed_side_three_pole_determinant [IsDomain R] [CharZero R]
    (a u r s : R) (c : Segre.Col R)
    (rel : fixedSideProjection a u (0:R) r s=⟨0,0,0⟩) :
    let p:=headCoeff (fixedSideDiagonal a u r s) 1
    let q:=headCoeff (fixedSideCandidate a u r s) 3
    12*Segre.det p q c=(-256*a)*Segre.det (actualThirdHeadB a u r s) (actualThirdHeadE a u r s) c := by
  let p:=headCoeff (fixedSideDiagonal a u r s) 1
  let q:=headCoeff (fixedSideCandidate a u r s) 3
  let G:=twoJetPoint (C a) (X:R[X])
  let H:=thirdEulerPoint (C a) (X:R[X])
  let q₃:=headCoeff (fixedSideProjection H (C u) (X:R[X]) (C r) (C s)) 3
  have G0 : G.eval 0=a := by simp [G,twoJetPoint]
  have Gmove : H=G+(X:R[X])^3*C (a^4) := by
    simp only [H,G,thirdEulerPoint,map_pow]
  have bump : q₃=add q (scale (a^4) p) := by
    change headCoeff (fixedSideProjection H (C u) (X:R[X]) (C r) (C s)) 3=_
    rw [Gmove]
    exact fixed_side_coeff_three_cubic_shift a u r s (a^4) G G0
  have first : scale a p=scale (-16) (actualThirdHeadB a u r s) :=
    actual_center_zero_diagonal_projected_pole a u r s rel
  have third : scale 12 q₃=scale 16 (add (scale (-12*a) (actualThirdHeadB a u r s))
      (scale (a^2) (actualThirdHeadE a u r s))) :=
    actual_center_zero_fixed_third_head a u r s rel
  exact center_zero_third_head_signed_determinant a p q q₃ _ _ c first third bump

/-- Actual local h₀ after the common diagonal correction has
canceled. The right side is now a compact five-pole stencil. -/
theorem actual_center_zero_h0_three_pole_equation [IsDomain R] [CharZero R] [IsLocalRing R]
    (g u v a half t h₀ h₁ : R) (inv : (2:R)*half=1)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0)
    (puncture : v≠0) (small : IsLocalRing.residue R v=0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (near : g-twoJetPoint a v=v^3*t)
    (actual₀ : archiveRawNormalizedR g u v 0=v^3*h₀)
    (actual₁ : archiveRawNormalizedR g u v 1=v^3*h₁)
    (gate : rawGate g u v=0)
    (live₂ : IsLocalRing.residue R (archiveRawNormalizedR a u 0 2)≠0) :
    let ρ:=IsLocalRing.residue R
    let r:=archiveRawNormalizedR a u (0:R)
    let C₃:=normalized a u (0:R) 3
    let B:=actualThirdHeadB a u (r 2) (r 3)
    let E:=actualThirdHeadE a u (r 2) (r 3)
    12*(ρ ((rawGatePoly u (0:R)).derivative.eval a)*ρ h₀)=
      (-256*ρ a)*Segre.det (mapColumn ρ B) (mapColumn ρ E) (mapColumn ρ C₃) := by
  let ρ:=IsLocalRing.residue R
  let r:=archiveRawNormalizedR a u (0:R)
  let C₃:=normalized a u (0:R) 3
  let p:=headCoeff (fixedSideDiagonal a u (r 2) (r 3)) 1
  let q:=headCoeff (fixedSideCandidate a u (r 2) (r 3)) 3
  have h : ρ ((rawGatePoly u (0:R)).derivative.eval a)*ρ h₀=
      Segre.det (mapColumn ρ p) (mapColumn ρ q) (mapColumn ρ C₃) :=
    actual_center_zero_h0_projected_determinant g u v a half t h₀ h₁ inv clean root
      puncture small same near actual₀ actual₁ gate live₂
  have rel : fixedSideProjection a u 0 (r 2) (r 3)=⟨0,0,0⟩ :=
    actual_center_zero_frozen_side_relation a u clean root
  have wire := center_zero_fixed_side_three_pole_determinant a u (r 2) (r 3) C₃ rel
  have moved := congrArg ρ wire
  dsimp only at moved ⊢
  rw [h]
  simpa only [map_mul,map_neg,map_ofNat,map_small_det] using moved

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
