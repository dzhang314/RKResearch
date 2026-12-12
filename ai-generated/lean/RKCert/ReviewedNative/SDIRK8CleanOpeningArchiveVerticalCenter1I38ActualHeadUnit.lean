module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueLiteralGate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueActualDeckFit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ActualHeadUnitOfDeck
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4Pair

@[expose] public section

/-! The actual head is a unit in the oriented residue. All
finite gate/column and marked pair hypotheses are discharged
by earlier checked leaves; the domain and named live lift
remain the original ones. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open NormalizedTable
open VerticalCenter1Model (centerOneCubic center_one_cubic_map)

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]

theorem i38_monic_center_one_actual_head_unit (F : PointField→+*IsLocalRing.ResidueField R)
    (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (orientation : IsLocalRing.residue R u=559) (live : IsLocalRing.residue R a≠0)
    (hp : (1031:IsLocalRing.ResidueField R)=0) (slope : IsUnit (i38MonicScale a u)) :
    IsUnit (IsLocalRing.residue R (i38MonicLiteralHead a u)) := by
  let ρ:=IsLocalRing.residue R
  have root : centerOneCubic (559:IsLocalRing.ResidueField R) (ρ a)=0 := by
    have h:=congrArg ρ cubic
    rw [center_one_cubic_map,orientation,map_zero] at h
    exact h
  obtain ⟨d,q₀,q₁⟩:=i38_monic_residue_actual_deck_fit ρ a u live clean cubic hp orientation
    slope root i38_cubic_literal_gate_zero i38_cubic_all_normalized_stock_fits i38_cubic_p4_pair_checked
  exact i38_monic_actual_head_unit_of_deck F a u clean cubic orientation live hp root d q₀ q₁

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
