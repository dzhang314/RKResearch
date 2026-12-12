module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4Model
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4MassLadder
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckPushData

@[expose] public section

/-! One stock right-push pilot: mass, front index zero,
puncture coefficient two. The compact paid powers have
already replaced the full rear-hop polynomial. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0.ExteriorPencil MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicP4PushRecorded (s : Fin 3) (i : Fin 4) : I38CubicTime 2 :=
  i38CubicTimeData 2 ((i38ResidueP4Push.getD s.val []).getD i.val [])

theorem i38_cubic_p4_push_mass0_coeff2 :
    MonicCoefficientModel.coeff (push (historicalKernel i38CubicShortG .mass)
      (historicalForms i38CubicShortG i38CubicShortV 0 0 false) 0) (2:Fin 3)=
      MonicCoefficientModel.coeff (i38CubicP4PushRecorded 0 0) (2:Fin 3) := by
  rw [i38_cubic_p4_compact_rear,i38_p4_push_mass_ladder]
  change MonicCoefficientModel.coeff (i38P4MassPush i38CubicP4Rear 0) (2:Fin 3)=_
  rw [i38_jet3_coeff_p4_mass]
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
