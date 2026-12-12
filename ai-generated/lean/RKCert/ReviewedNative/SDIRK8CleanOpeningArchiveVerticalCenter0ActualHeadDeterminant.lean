module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualCubicRawHeads
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MarkedCubeFourthPair

@[expose] public section

/-! Clear the common unknown diagonal correction using the
actual raw gate. The remaining determinant is wholly described
by the exact centered projection coefficients p and q. A third
coefficient or a residue unit is not evaluated here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn)
open VerticalCenter0TwoJet VerticalCenter0Model SegreProjectedHead
open VerticalCenter0Sparse (exact_clean_center_zero_raw_R01_zero_on_cubic)
open VerticalCenter0Deck (center_zero_cube_gate_relation)
open VerticalCenter2Model (rawGate rawGatePoly)

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem map_small_det (f : R→+*S) (x y z : Segre.Col R) :
    f (Segre.det x y z)=Segre.det (mapColumn f x) (mapColumn f y) (mapColumn f z) := by
  simp only [mapColumn,Segre.det,map_add,map_sub,map_mul]

/-- Exact actual head after one paid lifted cubic comparison.
The determinant is an input for a later bounded arithmetic
proof; neither this determinant nor h₀ is asserted nonzero. -/
theorem actual_center_zero_h0_projected_determinant [IsDomain R] [CharZero R] [IsLocalRing R]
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
    let c:=normalized a u (0:R)
    let p:=headCoeff (fixedSideDiagonal a u (r 2) (r 3)) 1
    let q:=headCoeff (fixedSideCandidate a u (r 2) (r 3)) 3
    ρ ((rawGatePoly u (0:R)).derivative.eval a)*ρ h₀=
      Segre.det (mapColumn ρ p) (mapColumn ρ q) (mapColumn ρ (c 3)) := by
  let ρ:=IsLocalRing.residue R
  let r:=archiveRawNormalizedR a u (0:R)
  let c:=normalized a u (0:R)
  let p:=headCoeff (fixedSideDiagonal a u (r 2) (r 3)) 1
  let q:=headCoeff (fixedSideCandidate a u (r 2) (r 3)) 3
  let G:=twoJetPoint (C a) (X:R[X])
  let A (i : Fin 4):=literalZeroRawG u a i
  let E (i : Fin 4):=(rawZeroCofactorPath G u i).coeff 3
  have rel : fixedSideProjection a u 0 (r 2) (r 3)=⟨0,0,0⟩ :=
    actual_center_zero_frozen_side_relation a u clean root
  obtain ⟨hA₀,hA₁,hE₀,hE₁⟩:=fixed_side_reads_both_cofactor_heads a u half (r 2) (r 3) inv rel
  obtain ⟨a₀,a₁⟩:=actual_center_zero_cubic_raw_heads g u v a half t h₀ h₁
    inv clean root puncture small same near actual₀ actual₁
  have hR (i : Fin 4) : ρ (archiveRawNormalizedR g u v i)=ρ (r i) := by
    change ρ (archiveRawNormalizedR g u v i)=ρ (archiveRawNormalizedR a u (0:R) i)
    rw [archive_raw_normalized_R_map,archive_raw_normalized_R_map,same,small,map_zero]
  have after : ρ h₀*ρ (r 3)=ρ h₁*ρ (r 2) := by
    simpa only [map_mul,hR] using congrArg ρ
      (center_zero_cube_gate_relation g u v h₀ h₁ puncture actual₀ actual₁ gate)
  have id₂ : ρ (r 2)=Segre.det (mapColumn ρ (c 0)) (mapColumn ρ (c 1)) (mapColumn ρ (c 3)) :=
    map_small_det ρ (c 0) (c 1) (c 3)
  obtain ⟨z₀,z₁⟩:=exact_clean_center_zero_raw_R01_zero_on_cubic a u clean root
  have idD : (rawGatePoly u (0:R)).derivative.eval a=A 0*r 3-A 1*r 2 :=
    literal_zero_diagonal_gate_D u a z₀ z₁
  change ρ ((rawGatePoly u (0:R)).derivative.eval a)*ρ h₀=_
  rw [idD,map_sub,map_mul,map_mul]
  exact actual_head_two_projected_columns (ρ (r 2)) (ρ (r 3)) (ρ h₀) (ρ h₁)
    (ρ (A 0)) (ρ (A 1)) (ρ (E 0)) (ρ (E 1)) (ρ t)
    (mapColumn ρ (c 0)) (mapColumn ρ (c 1)) (mapColumn ρ (c 3)) (mapColumn ρ p) (mapColumn ρ q)
    live₂ id₂ after a₀ a₁
    (by simpa only [map_mul,map_small_det] using congrArg ρ hA₀)
    (by simpa only [map_mul,map_neg,map_small_det] using congrArg ρ hA₁)
    (by simpa only [map_mul,map_small_det] using congrArg ρ hE₀)
    (by simpa only [map_mul,map_neg,map_small_det] using congrArg ρ hE₁)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
