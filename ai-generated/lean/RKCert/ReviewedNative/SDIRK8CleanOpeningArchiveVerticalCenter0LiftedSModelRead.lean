module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CompactSModelRead
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap

@[expose] public section

/-! Relate the reduced algebraic center in the actual lifted
valuation ring to the compact integer S expression. Both
cofactors and C3 are mapped from the same exact lift. This
stage asserts no numerical residue, unit, or contradiction. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0MomentModel
open NormalizedTable SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn normalized_map)
open VerticalCenter0Euler
open VerticalCenter0Model (centerZeroCubic center_zero_cubic_map)

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem compact_B_map (f : R→+*S) (a y z : R) :
    mapColumn f (compactCenterZeroB a y z)=compactCenterZeroB (f a) (f y) (f z) := by
  simp only [compactCenterZeroB,projectedMomentPair,upperMomentThree,mapColumn,
    _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale,
    map_add,map_sub,map_mul,map_neg,map_ofNat,map_one]

private theorem compact_E_map (f : R→+*S) (a x y z : R) :
    mapColumn f (compactCenterZeroE a x y z)=compactCenterZeroE (f a) (f x) (f y) (f z) := by
  simp only [compactCenterZeroE,projectedMomentPair,upperMomentThree,upperMomentTwo,mapColumn,
    _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.scale,
    _root_.RKResearch.Certified.PolynomialRankOneConstantColumns.add,
    map_add,map_sub,map_mul,map_neg,map_ofNat,map_pow]

/-- Exactly the right-hand three-pole scalar of the native
actual head equation, read at the residue of the same lifted
center. R₂ and R₃ are the actual normalized cofactors. -/
theorem actual_center_zero_lifted_S_read [IsDomain R] [CharZero R] [IsLocalRing R]
    (a u : R) (f : PointField→+*IsLocalRing.ResidueField R)
    (orient : IsLocalRing.residue R u=559)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0) :
    let ρ:=IsLocalRing.residue R
    let r:=archiveRawNormalizedR a u (0:R)
    let C₃:=normalized a u (0:R) 3
    Segre.det (mapColumn ρ (actualThirdHeadB a u (r 2) (r 3)))
      (mapColumn ρ (actualThirdHeadE a u (r 2) (r 3))) (mapColumn ρ C₃)=
      _root_.RKResearch.Certified.IntegerPolyRootReplay.Packing.read (ρ a) compactSExpr := by
  let F:=IsLocalRing.ResidueField R
  let ρ:=IsLocalRing.residue R
  let r:=archiveRawNormalizedR a u (0:R)
  let r':=archiveRawNormalizedR (ρ a) (559:F) (0:F)
  let C₃:=normalized a u (0:R) 3
  let Q:=compactCenterZeroQ a u (r 2) (r 3)
  let Q':=compactCenterZeroQ (ρ a) (559:F) (r' 2) (r' 3)
  have uMap : ρ u=(559:F) := orient
  have zeroMap : ρ (0:R)=(0:F) := map_zero ρ
  have rMap (i : Fin 4) : ρ (r i)=r' i := by
    change ρ (archiveRawNormalizedR a u (0:R) i)=archiveRawNormalizedR (ρ a) (559:F) (0:F) i
    rw [archive_raw_normalized_R_map,uMap,zeroMap]
  have cMap : mapColumn ρ C₃=normalized (ρ a) (559:F) (0:F) 3 := by
    change mapColumn ρ (normalized a u (0:R) 3)=_
    rw [normalized_map,uMap,zeroMap]
  have qMap : (fun i=>ρ (Q i))=Q' := by
    change (fun i=>ρ (compactCenterZeroQ a u (r 2) (r 3) i))=
      compactCenterZeroQ (ρ a) (559:F) (r' 2) (r' 3)
    rw [compact_center_zero_Q_map,uMap,rMap 2,rMap 3]
  have mMap (j : ℕ) : ρ (shiftedRightMoment Q j)=shiftedRightMoment Q' j := by
    rw [shifted_right_moment_map,qMap]
  have root' : centerZeroCubic (559:F) (ρ a)=0 := by
    have h:=congrArg ρ root
    rw [center_zero_cubic_map,uMap,zeroMap] at h
    exact h
  have live:=exact_clean_center_zero_cubic_live a u clean root
  have rel : fixedSideProjection a u (0:R) (r 2) (r 3)=⟨0,0,0⟩ :=
    actual_center_zero_frozen_side_relation a u clean root
  have h:=actual_center_zero_compact_projected_poles a u (r 2) (r 3) live rel
  have B : actualThirdHeadB a u (r 2) (r 3)=compactCenterZeroB a
      (shiftedRightMoment Q 4) (shiftedRightMoment Q 5) := h.1
  have E : actualThirdHeadE a u (r 2) (r 3)=compactCenterZeroE a
      (shiftedRightMoment Q 3) (shiftedRightMoment Q 4) (shiftedRightMoment Q 5) := h.2
  change Segre.det (mapColumn ρ (actualThirdHeadB a u (r 2) (r 3)))
    (mapColumn ρ (actualThirdHeadE a u (r 2) (r 3))) (mapColumn ρ C₃)=_
  rw [B,E,compact_B_map,compact_E_map,mMap 3,mMap 4,mMap 5,cMap]
  exact (read_compact_center_zero_S f (ρ a) root').symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0MomentModel
