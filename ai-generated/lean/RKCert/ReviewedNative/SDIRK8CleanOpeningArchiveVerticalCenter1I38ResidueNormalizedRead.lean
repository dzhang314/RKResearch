module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueNormalizedWW
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueGateComparison

@[expose] public section

/-! From checked model table entries to the actual normalized
column. This only composes three literal signed moment reads;
the moment and polar arithmetic remain separate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.ExteriorPencil.NormalizedColumns
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

local instance : Fact (1<1031) := ⟨by decide⟩

theorem i38_cubic_stock_normalized_fits (i : Fin 4)
    (clean : (559:I38CubicTime 4)^2=1+2*(559:I38CubicTime 4))
    (table : ∀(kind : MomentSlot) (rear front : Bool) (j : Fin 5),
      i38CubicWeightedMoment i kind rear front j.val=i38CubicMomentTableSlot i kind rear front j.val) :
    normalized i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i=
      i38CubicNormalizedFromBank i := by
  let z:=i38NormalizedFlags i
  let G:=i38CubicTimeDiagonal
  let U:=(559:I38CubicTime 4)
  let V:=i38CubicTimeRear
  let f:=i38StockLeg G U z.1
  let p:=i38StockLeg G V z.2.1
  have h (kind : MomentSlot) :
      a01PairTable G (historicalWord kind) f p=i38CubicTimeTable i kind := by
    funext rear front
    exact i38_cubic_stock_table_fits i kind rear front clean (table kind rear front)
  have e₀ : a01PairTable G [] f p=i38CubicTimeTable i .mass := h .mass
  have e₁ : a01PairTable G [none] f p=i38CubicTimeTable i .strict := h .strict
  have e₂ : a01PairTable G [some 0] f p=i38CubicTimeTable i .clock := h .clock
  change normalized G U V i=_
  rw [i38_normalized_stock_pair_projection]
  change scale (z.2.2:I38CubicTime 4)
    (a01Triple (a01PairTable G [] f p) (a01PairTable G [none] f p) (a01PairTable G [some 0] f p))=_
  rw [e₀,e₁,e₂] <;> rfl

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
