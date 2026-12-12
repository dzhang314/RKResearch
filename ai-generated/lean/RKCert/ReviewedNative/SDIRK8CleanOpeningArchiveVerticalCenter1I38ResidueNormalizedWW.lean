module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueMomentPilot
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Evaluate only the normalized W/W column from the literal
time-table checkpoints. No moment expression or earlier
power is reduced. Each coordinate has five separate checks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0 MonicCoefficientModel
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicTimeTable (i : Fin 4) (kind : MomentSlot) : Two (I38CubicTime 4) :=
  fun rear front=>i38CubicTimeData 4 (i38CubicMomentTableData i kind rear front)

noncomputable def i38CubicNormalizedFromBank (i : Fin 4) : Segre.Col (I38CubicTime 4) :=
  let t:=i38CubicTimeTable i
  scale ((i38NormalizedFlags i).2.2:I38CubicTime 4)
    (a01Triple (t .mass) (t .strict) (t .clock))

noncomputable def i38CubicNormalizedData (i : Fin 4) : Segre.Col (I38CubicTime 4) :=
  let t:=i38ResidueReplayColumns.getD i.val []
  ⟨i38CubicTimeData 4 (t.getD 0 []),i38CubicTimeData 4 (t.getD 1 []),
    i38CubicTimeData 4 (t.getD 2 [])⟩

theorem i38_residue_col_ext {S : Type*} (p q : Segre.Col S) (a : p.a=q.a)
    (b : p.b=q.b) (c : p.c=q.c) : p=q := by
  cases p; cases q; simp_all

theorem i38_cubic_normalized_ww_checked :
    i38CubicNormalizedFromBank 3=i38CubicNormalizedData 3 := by
  apply i38_residue_col_ext
  all_goals
    apply Model.eq_fields
    intro j
    fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
