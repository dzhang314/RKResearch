module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualThreePoleDeterminant
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0LiftedSModelRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CompactSArithmetic

@[expose] public section

/-! The three-pole scalar with the existing cubic multiplier
makes the actual lifted cofactor head a unit. No conclusion
about the divided marked determinant is part of this lemma. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open NormalizedTable
open VerticalCenter0TwoJet (twoJetPoint)
open VerticalCenter0Model (centerZeroCubic center_zero_cubic_map)
open VerticalCenter2Model (rawGate)
open VerticalCenter0MomentModel (actual_center_zero_lifted_S_read read_scaled_compact_S_mul_mu)

variable {R : Type*} [CommRing R]

/-- The actual h₀, not a coefficient on an unrelated formal
path, is a unit in the same lifted local domain. -/
theorem actual_center_zero_h0_unit_of_paid_scalar [IsDomain R] [CharZero R] [IsLocalRing R]
    (g u v a half t h₀ h₁ : R) (f : PointField→+*IsLocalRing.ResidueField R)
    (inv : (2:R)*half=1)
    (orient : IsLocalRing.residue R u=559)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0)
    (puncture : v≠0) (small : IsLocalRing.residue R v=0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (near : g-twoJetPoint a v=v^3*t)
    (actual₀ : archiveRawNormalizedR g u v 0=v^3*h₀)
    (actual₁ : archiveRawNormalizedR g u v 1=v^3*h₁)
    (gate : rawGate g u v=0)
    (live₂ : IsLocalRing.residue R (archiveRawNormalizedR a u 0 2)≠0) :
    IsUnit h₀ := by
  let ρ:=IsLocalRing.residue R
  let F:=IsLocalRing.ResidueField R
  have uMap : ρ u=(559:F) := orient
  have zeroMap : ρ (0:R)=(0:F) := map_zero ρ
  have root' : centerZeroCubic (559:F) (ρ a)=0 := by
    have h:=congrArg ρ root
    rw [center_zero_cubic_map,uMap,zeroMap] at h
    exact h
  have h:=actual_center_zero_h0_three_pole_equation g u v a half t h₀ h₁
    inv clean root puncture small same near actual₀ actual₁ gate live₂
  have bridge:=actual_center_zero_lifted_S_read a u f uMap clean root
  dsimp only at h bridge
  rw [bridge] at h
  have μ := read_scaled_compact_S_mul_mu f (ρ a) root'
  have twelve : IsUnit (12:PointField) := isUnit_iff_exists_inv.mpr ⟨86,by decide⟩
  have live : (12:F)≠0 := by simpa only [map_ofNat] using (twelve.map f).ne_zero
  apply (IsLocalRing.residue_ne_zero_iff_isUnit h₀).mp
  intro dead
  simp only [dead,mul_zero] at h
  apply live
  rw [←μ,←h,zero_mul]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
