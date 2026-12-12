module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ActualHeadMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueHeadWordRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCubicScalars
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial

@[expose] public section

/-! Transfer the already checked scalar head unit through the
oriented cubic map. All six actual deck matches and the two
front constant matches remain explicit hypotheses here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial NormalizedTable
open VerticalCenter1Model (centerOneCubic)

local instance : Fact (1<1031) := ⟨by decide⟩

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]

theorem i38_monic_actual_head_unit_of_deck (F : PointField→+*IsLocalRing.ResidueField R)
    (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (orientation : IsLocalRing.residue R u=559) (live : IsLocalRing.residue R a≠0)
    (hp : (1031:IsLocalRing.ResidueField R)=0)
    (root : centerOneCubic (559:IsLocalRing.ResidueField R) (IsLocalRing.residue R a)=0)
    (deck : ∀i,archiveMapPair (IsLocalRing.residue R) (i38MonicHeadDeck a u i)=
      archiveMapPair (i38CubicMap (IsLocalRing.residue R a) hp root) (i38CubicHeadDeck i))
    (q₀ : IsLocalRing.residue R ((i38MonicStrippedQ a u 0).eval 0)=
      i38CubicMap (IsLocalRing.residue R a) hp root (i38CubicHeadQ 0))
    (q₁ : IsLocalRing.residue R ((i38MonicStrippedQ a u 1).eval 0)=
      i38CubicMap (IsLocalRing.residue R a) hp root (i38CubicHeadQ 1)) :
    IsUnit (IsLocalRing.residue R (i38MonicLiteralHead a u)) := by
  let ρ:=IsLocalRing.residue R
  let ϕ:=i38CubicMap (ρ a) hp root
  let d:=fun i=>archiveMapPair ϕ (i38CubicHeadDeck i)
  have ga : ϕ i38CubicA=ρ a := i38_cubic_map_a (ρ a) hp root
  obtain ⟨hx,hz⟩:=i38_monic_fourth_slot_Xsq F a u clean cubic orientation live
  have e:=i38_monic_literal_head_map_read ρ a u clean cubic hx hz
  have ee (j : Fin 3) :
      ϕ (i38CubicHeadE j)=historicalOrdinaryE (ρ a) 1 d j := by
    rw [←i38_cubic_head_e_checked,row_E_map,ga,map_one]
  have oo (j : Fin 3) :
      ϕ (i38CubicHeadO j)=historicalOrdinaryO (ρ a) 1 d j := by
    rw [←i38_cubic_head_o_checked,row_O_map,ga,map_one]
  change ρ (i38MonicLiteralHead a u)=
    i38CenterOneWordHeadFactor (ρ a) (ρ u) (ρ ((i38MonicStrippedQ a u 0).eval 0))
      (ρ ((i38MonicStrippedQ a u 1).eval 0))
      (fun i=>historicalOrdinaryE (ρ a) 1 (fun j=>archiveMapPair ρ (i38MonicHeadDeck a u j)) i)
      (fun i=>historicalOrdinaryO (ρ a) 1 (fun j=>archiveMapPair ρ (i38MonicHeadDeck a u j)) i) at e
  have deq : (fun j=>archiveMapPair ρ (i38MonicHeadDeck a u j))=d := funext deck
  rw [deq,orientation,q₀,q₁,←funext ee,←funext oo] at e
  have uϕ : ϕ (559:I38ResidueCubic)=(559:IsLocalRing.ResidueField R) := by
    simp only [map_ofNat]
  have h :
      i38CenterOneWordHeadFactor (ρ a) (559:IsLocalRing.ResidueField R)
        (ϕ (i38CubicHeadQ 0)) (ϕ (i38CubicHeadQ 1))
        (fun j=>ϕ (i38CubicHeadE j)) (fun j=>ϕ (i38CubicHeadO j))=
      ϕ (i38CenterOneWordHeadFactor i38CubicA (559:I38ResidueCubic)
        (i38CubicHeadQ 0) (i38CubicHeadQ 1) i38CubicHeadE i38CubicHeadO) := by
    calc
      _=i38CenterOneWordHeadFactor (ϕ i38CubicA) (ϕ (559:I38ResidueCubic))
        (ϕ (i38CubicHeadQ 0)) (ϕ (i38CubicHeadQ 1))
        (fun j=>ϕ (i38CubicHeadE j)) (fun j=>ϕ (i38CubicHeadO j)) :=
        congrArg₂ (fun x u'=>i38CenterOneWordHeadFactor x u' (ϕ (i38CubicHeadQ 0))
          (ϕ (i38CubicHeadQ 1)) (fun j=>ϕ (i38CubicHeadE j)) (fun j=>ϕ (i38CubicHeadO j)))
          ga.symm uϕ.symm
      _=_ := (i38_center_one_word_head_factor_map ϕ i38CubicA 559
        (i38CubicHeadQ 0) (i38CubicHeadQ 1) i38CubicHeadE i38CubicHeadO).symm
  rw [h,i38_cubic_head_factor_checked] at e
  have hi : IsUnit (i38CubicPack i38ResidueReplayHead) :=
    isUnit_iff_exists_inv.mpr ⟨i38CubicPack i38ResidueReplayHeadInverse,
      i38_cubic_head_inverse_checked⟩
  rw [e]
  exact hi.map ϕ

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
