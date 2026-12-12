module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2OrdinarySuffixScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualFourthTransport

@[expose] public section

/-! Bind the exact fourth peel to the paid physical R₀ quotient and
the original cofactor gate. The cleared ordinary determinant is
not assumed nonzero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut ArchiveQ0 Moment.PrincipalPower
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Deck VerticalCenter2Suffix
open VerticalCenter2Row0 VerticalCenter2Projected

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem actual_center_two_peeled_minor
    (f : NormalizedTable.PointField→+*IsLocalRing.ResidueField R) (g u v a w : R)
    (orient : IsLocalRing.residue R u=559) (center : IsLocalRing.residue R v=2)
    (same : IsLocalRing.residue R a=IsLocalRing.residue R g)
    (ng : IsLocalRing.residue R a≠0) (puncture : v-2≠0)
    (clean : u^2=1+2*u) (cubic : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1)
    (near : Near (v-2) 3 g ((rawGateSecondPath u a w).eval (v-2)))
    (gate : rawGate g u v=0) :
    let η:=v-2
    let r:=archiveRawNormalizedR g u v
    ∃ (p : Fin 6→Pair R) (h₀ h₁ s : R),
      archiveRawReducedDeck g u v=rescaleDeck η p ∧
      r 0=η*h₀ ∧ r 1=η*h₁ ∧
      IsUnit (r 2) ∧ IsUnit h₀ ∧ IsUnit s ∧ s*r 2=h₀ ∧ h₁=s*r 3 ∧
      IsLocalRing.residue R h₀=
        IsLocalRing.residue R ((rawCofactorPath (rawGateSecondPath u a w) u 0).coeff 1) ∧
      p 2=row0P2 g u h₀ h₁ ∧
      archiveCenterMinor 2 g u v ((3:Fin 4).succAbove)=
        η^12*s^3*incidenceDet (factoredOrdinaryRow 2 η g v (archiveCleanForwardNumerator u)
          (2+4*u) (putFourth p (projectedFourthWitness g u v h₀ h₁)) (-g*verticalRest 2 v*r 2)) := by
  let ρ:=IsLocalRing.residue R
  let η:=v-2
  let G:=rawGateSecondPath u a w
  let r:=archiveRawNormalizedR g u v
  have ga : G.eval 0=a := raw_gate_second_path_constant u a w
  obtain ⟨p,deck,_,_⟩:=actual_center_two_deck_transport g u v a G ga clean cubic near
  obtain ⟨h₀,q₀,read⟩:=actual_center_two_R0_principal_head ρ g u v a G center ga clean cubic near
  have unit0 : IsUnit h₀ := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ h₀≠0
    rw [read]
    exact center_two_path_first_residue_ne_zero f u a w orient ng clean cubic inverse
  have rb : centerTwoCubic (559:IsLocalRing.ResidueField R) (ρ g)=0 := by
    have ou : ρ u=(559:IsLocalRing.ResidueField R) := orient
    have sa : ρ a=ρ g := same
    simpa only [center_two_cubic_map,map_zero,ou,sa] using congrArg ρ cubic
  have unit2 : IsUnit (r 2) := actual_center_two_R2_unit f g u v orient center clean rb
  obtain ⟨j,inv⟩:=isUnit_iff_exists_inv'.mp unit2
  let s:=j*h₀
  let h₁:=s*r 3
  have units : IsUnit s := (isUnit_iff_exists_inv.mpr ⟨r 2,inv⟩).mul unit0
  obtain ⟨q₁,sl,p₂,p₄⟩:=actual_fourth_peel_from_quotient g u v h₀ j p puncture gate q₀ inv deck
  refine ⟨p,h₀,h₁,s,deck,q₀,q₁,unit2,unit0,units,sl,rfl,read,p₂,?_⟩
  exact actual_center_two_minor_fourth_peel η g u v s p
    (projectedFourthWitness g u v h₀ h₁) deck p₄

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
