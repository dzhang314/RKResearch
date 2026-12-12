module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4Model
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4FrontData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The only closed checks are three weights in ZMod 1031.
Their equations are transported to the three-slot model.
The resulting fronts use scalar weights on the right. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel ArchiveQ0.ExteriorPencil

local instance : Fact (1<1031) := ⟨by decide⟩

private noncomputable def i38_front_model_const {A : Type*} [CommRing A] [Nontrivial A]
    {n : ℕ} (m : Fin (n+1)→A) : A→+*Model m where
  toFun := constant
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply toAdjoinRoot_injective (m:=m)
    simp only [toAdjoinRoot_constant,map_add]
  map_mul' a b := by
    apply toAdjoinRoot_injective (m:=m)
    simp only [toAdjoinRoot_constant,map_mul]

def i38P4FrontWeight (i : Fin 3) : ℕ :=
  i38ResidueP4FrontWeights.getD i.val 0

theorem i38_cubic_p4_front_weights :
    i38DeckFrontA0 (559:I38CubicTime 2)=(i38P4FrontWeight 0:I38CubicTime 2) ∧
      i38DeckFrontA1 (559:I38CubicTime 2)=(i38P4FrontWeight 1:I38CubicTime 2) ∧
      i38DeckFrontA2 (559:I38CubicTime 2)=(i38P4FrontWeight 2:I38CubicTime 2) := by
  let f:= (i38_front_model_const (i38JetTail I38ResidueCubic 2)).comp
    (i38_front_model_const i38ResidueCubicTail)
  have z₀ : i38DeckFrontA0 (559:ZMod 1031)=(i38P4FrontWeight 0:ZMod 1031) := by decide
  have z₁ : i38DeckFrontA1 (559:ZMod 1031)=(i38P4FrontWeight 1:ZMod 1031) := by decide
  have z₂ : i38DeckFrontA2 (559:ZMod 1031)=(i38P4FrontWeight 2:ZMod 1031) := by decide
  refine ⟨?_,?_,?_⟩
  · simpa only [i38DeckFrontA0,map_mul,map_pow,map_sub,map_one,map_ofNat,map_natCast] using
      congrArg f z₀
  · simpa only [i38DeckFrontA1,map_mul,map_neg,map_sub,map_one,map_ofNat,map_natCast] using
      congrArg f z₁
  · simpa only [i38DeckFrontA2,map_mul,map_pow,map_sub,map_one,map_ofNat,map_natCast] using
      congrArg f z₂

noncomputable def i38CubicP4FrontScaled (b : Bool) : Vectors (I38CubicTime 2) :=
  let g:=i38CubicShortG
  let g₂:=i38CubicShortPower 2
  let g₃:=i38CubicShortPower 3
  let c₀:=(i38P4FrontWeight 0:I38CubicTime 2)
  let c₁:=(i38P4FrontWeight 1:I38CubicTime 2)
  let c₂:=(i38P4FrontWeight 2:I38CubicTime 2)
  let n:=i38CubicDeckQ 1
  let d:=i38CubicDeckQ 0
  if b then ![-((n*g₂)*c₀),(d*g₂)*c₀-(n*g)*c₁,
    (d*g)*c₁+(d*g)*c₁-n*c₂,d*c₂+d*c₂+d*c₂]
  else ![-(g₃*c₀),g₂*c₀-g₂*c₁,g*c₁-g*c₂,c₂]

noncomputable def i38CubicP4FrontLiteral (b : Bool) (i : Fin 4) : I38CubicTime 2 :=
  i38CubicTimeData 2 ((i38ResidueP4FrontLegs.getD (if b then 1 else 0) []).getD i.val [])

theorem i38_cubic_p4_front_scaled (b : Bool) :
    i38CubicP4Front b=i38CubicP4FrontScaled b := by
  have ⟨h₀,h₁,h₂⟩:=i38_cubic_p4_front_weights
  cases b <;> simp only [i38CubicP4Front,i38CubicP4FrontScaled,h₀,h₁,h₂,
    ite_true,Bool.false_eq_true,ite_false]
  all_goals
    funext i
    fin_cases i <;> simp <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
