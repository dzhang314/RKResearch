module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2BasisPilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedColumns

@[expose] public section

/-! A single actual exterior coordinate, not a determinant table.
Column 1 is the signed Y(W(g,u),J(g,v)); its marked-polar read
is a useful small proxy for the most expensive coordinate of R0. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Checkpoint
open ArchiveQ0.ExteriorPencil.NormalizedColumns

local instance : Fact (1<1031) := ⟨by decide⟩

def anchor {R : Type*} [CommRing R] (g : R) : R :=
  (normalized g (559:R) (2:R) (1:Fin 4)).c

/-- This pays only this coordinate in the cubic quotient model. -/
theorem actual_normalized_anchor_cubic :
    anchor x3=(fromList [381,182,575]:D3) := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Checkpoint
