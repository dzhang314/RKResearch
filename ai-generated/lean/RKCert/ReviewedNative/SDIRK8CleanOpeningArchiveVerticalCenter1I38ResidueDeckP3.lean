module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckMiddlePush
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckPushData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueHeadWordRead
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Scalar slot 3: six supported push components, six
two-product table reads, and two final signed differences.
No decision sees an expanded pair tensor or a time jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.ReducedDeck

local instance : Fact (1<1031) := ⟨by decide⟩

def i38CubicP3PushRead (s : Fin 3) (j : Fin 2) : I38ResidueCubic :=
  i38CubicPack ((i38ResidueP3Push.getD s.val []).getD j.val (0,0,0))

def i38CubicP3TableRead (s : Fin 3) (b : Bool) : I38ResidueCubic :=
  i38CubicPack ((i38ResidueP3Table.getD s.val []).getD (if b then 1 else 0) (0,0,0))

noncomputable def i38CubicP3PushStock (s : Fin 3) : Vectors I38ResidueCubic :=
  leftPush (historicalKernel i38CubicA (i38DeckMomentKind s))
    (historicalForms i38CubicA 559 (i38CubicHeadQ 1) (i38CubicHeadQ 0) false)

theorem i38_cubic_p3_push_checked (s : Fin 3) :
    i38CubicP3PushStock s 1=i38CubicP3PushRead s 0 ∧
      i38CubicP3PushStock s 2=i38CubicP3PushRead s 1 := by
  constructor <;> fin_cases s <;> decide

theorem i38_cubic_p3_table_checked (s : Fin 3) (b : Bool) :
    historicalTable i38CubicA (559:I38ResidueCubic) 1 (i38DeckMomentKind s)
      ⟨i38CubicHeadQ 1,i38CubicHeadQ 0⟩ ⟨i38CubicHeadQ 2,i38CubicHeadQ 0⟩ b false=
      i38CubicP3TableRead s b := by
  rw [i38_center_left_table_push]
  change i38CenterRearTwo i38CubicA (i38CubicHeadQ 2) (i38CubicHeadQ 0) b 0*
      i38CubicP3PushStock s 1+
    i38CenterRearTwo i38CubicA (i38CubicHeadQ 2) (i38CubicHeadQ 0) b 1*
      i38CubicP3PushStock s 2=_
  rw [(i38_cubic_p3_push_checked s).1,(i38_cubic_p3_push_checked s).2]
  cases b <;> fin_cases s <;> decide

theorem i38_cubic_p3_pair_checked :
    historicalMiddlePair i38CubicA (559:I38ResidueCubic) 1 i38CubicHeadQ true=
      i38CubicHeadDeck 3 := by
  let T (s : MomentSlot):=historicalTable i38CubicA (559:I38ResidueCubic) 1 s
    ⟨i38CubicHeadQ 1,i38CubicHeadQ 0⟩ ⟨i38CubicHeadQ 2,i38CubicHeadQ 0⟩
  change (⟨T .strict false false*T .clock true false-T .strict true false*T .clock false false,
    T .strict false false*T .mass true false-T .strict true false*T .mass false false⟩ :
      Pair I38ResidueCubic)=_
  have e₀ (b : Bool) : T .mass b false=i38CubicP3TableRead 0 b := i38_cubic_p3_table_checked 0 b
  have e₁ (b : Bool) : T .clock b false=i38CubicP3TableRead 1 b := i38_cubic_p3_table_checked 1 b
  have e₂ (b : Bool) : T .strict b false=i38CubicP3TableRead 2 b := i38_cubic_p3_table_checked 2 b
  simp only [e₀,e₁,e₂]
  congr 1 <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
