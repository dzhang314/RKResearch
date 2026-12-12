module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueTimePilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCubicScalars
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38NormalizedBank

@[expose] public section

/-! The compact weight table reads one residue Taylor coefficient
from checked predecessor literals. The only decision in this
leaf is the fourth W/W strict ff coefficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open ArchiveQ0
open scoped BigOperators

local instance : Fact (1<1031) := ⟨by decide⟩

def i38MomentResidueKind : MomentSlot→ℕ
  | .mass=>0
  | .clock=>1
  | .strict=>2

def i38MomentResidueCell (rear front : Bool) : ℕ :=
  (if rear then 2 else 0)+(if front then 1 else 0)

def i38CubicMomentTableData (i : Fin 4) (kind : MomentSlot) (rear front : Bool) :
    List I38ResidueTriple :=
  (((i38ResidueReplayTable.getD i.val []).getD (i38MomentResidueKind kind) []).getD
    (i38MomentResidueCell rear front) [])

def i38CubicMomentTableSlot (i : Fin 4) (kind : MomentSlot) (rear front : Bool) (j : ℕ) :
    I38ResidueCubic :=
  i38CubicPack ((i38CubicMomentTableData i kind rear front).getD j i38CubicDataZero)

def i38CubicPowerSlot (k : Fin 8) (j : ℕ) : I38ResidueCubic :=
  i38CubicPack ((i38ResidueReplayGPower.getD k.val []).getD j i38CubicDataZero)

noncomputable def i38CubicWeightedMoment (i : Fin 4) (kind : MomentSlot)
    (rear front : Bool) (j : ℕ) : I38ResidueCubic :=
  let z:=i38NormalizedFlags i
  let s:=i38CubicD^2
  ∑ r : Fin 4,if r.val ≤ j then s^r.val*(∑ k : Fin 8,
    i38MomentAffineRead (559:I38ResidueCubic)
      (i38MomentWeightInt kind z.1 z.2.1 rear front r k)*
      i38CubicPowerSlot k (j-r.val)) else 0

theorem i38_cubic_weighted_moment_ww_strict_ff_four :
    i38CubicWeightedMoment 3 .strict false false 4=
      i38CubicMomentTableSlot 3 .strict false false 4 := by decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
