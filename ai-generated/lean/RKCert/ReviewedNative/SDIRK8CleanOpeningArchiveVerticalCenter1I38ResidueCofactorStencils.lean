module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCofactorCrossRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueShortProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The four signed cofactors from already paid b/c minors.
Each numerical coefficient uses three shallow products.
The 01 minor has no obligations in its two unused slots. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut MonicCoefficientModel
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (cofactors)

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicCofactorBank : Fin 4→I38CubicTime 4 :=
  cofactors i38CubicNormalizedData

noncomputable def i38CubicCofactorData (i : Fin 4) : I38CubicTime 4 :=
  i38CubicTimeData 4 (i38ResidueReplayR.getD i.val [])

private theorem i38_model_last_cross_coeff (s x y t p q : I38CubicTime 4)
    (tail : I38TimeOrder 3 (p-q)) (j : Fin 5) (small : j.val<3) :
    MonicCoefficientModel.coeff (s*(x-y+t*p)) j=
      MonicCoefficientModel.coeff (s*(x-y+t*q)) j := by
  apply i38_time_order_eq_coeff 3 _ _ _ j small
  have e : s*(x-y+t*p)-s*(x-y+t*q)=(s*t)*(p-q) := by ring
  rw [e]
  exact i38_time_order_mul_left 3 (by decide) (s*t) (p-q) tail

theorem i38_cubic_cofactor_0_checked :
    i38CubicCofactorBank 0=i38CubicCofactorData 0 := by
  let c:=i38CubicNormalizedData
  change Segre.det (c 1) (c 2) (c 3)=_
  rw [i38_det_bc_cross]
  change (c 1).a*i38CubicBCross 2 3-(c 2).a*i38CubicBCross 1 3+
    (c 3).a*i38CubicBCross 1 2=_
  rw [i38_cubic_cross23_checked,i38_cubic_cross13_checked,i38_cubic_cross12_checked]
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_cofactor_1_checked :
    i38CubicCofactorBank 1=i38CubicCofactorData 1 := by
  let c:=i38CubicNormalizedData
  change -Segre.det (c 0) (c 2) (c 3)=_
  rw [i38_det_bc_cross]
  change -((c 0).a*i38CubicBCross 2 3-(c 2).a*i38CubicBCross 0 3+
    (c 3).a*i38CubicBCross 0 2)=_
  rw [i38_cubic_cross23_checked,i38_cubic_cross03_checked,i38_cubic_cross02_checked]
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_cofactor_2_short_checked (j : Fin 3) :
    let k : Fin 5:=⟨j.val,lt_trans j.isLt (by decide : 3<5)⟩
    MonicCoefficientModel.coeff (i38CubicCofactorBank 2) k=
      MonicCoefficientModel.coeff (i38CubicCofactorData 2) k := by
  let c:=i38CubicNormalizedData
  let k : Fin 5:=⟨j.val,lt_trans j.isLt (by decide : 3<5)⟩
  change MonicCoefficientModel.coeff (Segre.det (c 0) (c 1) (c 3)) k=_
  rw [i38_det_bc_cross]
  change MonicCoefficientModel.coeff ((c 0).a*i38CubicBCross 1 3-(c 1).a*i38CubicBCross 0 3+
    (c 3).a*i38CubicBCross 0 1) k=_
  rw [i38_cubic_cross13_checked,i38_cubic_cross03_checked]
  have e:=i38_model_last_cross_coeff (1:I38CubicTime 4) ((c 0).a*i38CubicCofactorCrossData 4)
    ((c 1).a*i38CubicCofactorCrossData 2) (c 3).a _ _ i38_cubic_cross01_tail k j.isLt
  simp only [one_mul] at e
  rw [e]
  fin_cases j <;> decide

theorem i38_cubic_cofactor_3_short_checked (j : Fin 3) :
    let k : Fin 5:=⟨j.val,lt_trans j.isLt (by decide : 3<5)⟩
    MonicCoefficientModel.coeff (i38CubicCofactorBank 3) k=
      MonicCoefficientModel.coeff (i38CubicCofactorData 3) k := by
  let c:=i38CubicNormalizedData
  let k : Fin 5:=⟨j.val,lt_trans j.isLt (by decide : 3<5)⟩
  change MonicCoefficientModel.coeff (-Segre.det (c 0) (c 1) (c 2)) k=_
  rw [i38_det_bc_cross]
  change MonicCoefficientModel.coeff (-((c 0).a*i38CubicBCross 1 2-(c 1).a*i38CubicBCross 0 2+
    (c 2).a*i38CubicBCross 0 1)) k=_
  rw [i38_cubic_cross12_checked,i38_cubic_cross02_checked]
  have e:=i38_model_last_cross_coeff (-1:I38CubicTime 4) ((c 0).a*i38CubicCofactorCrossData 3)
    ((c 1).a*i38CubicCofactorCrossData 1) (c 2).a _ _ i38_cubic_cross01_tail k j.isLt
  simp only [neg_one_mul] at e
  rw [e]
  fin_cases j <;> decide

theorem i38_cubic_cofactor_tails :
    I38TimeOrder 3 (i38CubicCofactorBank 2-i38CubicCofactorData 2) ∧
      I38TimeOrder 3 (i38CubicCofactorBank 3-i38CubicCofactorData 3) := by
  constructor
  · intro j hj
    have h:=i38_cubic_cofactor_2_short_checked ⟨j.val,hj⟩
    change MonicCoefficientModel.coeff (i38CubicCofactorBank 2) j=
      MonicCoefficientModel.coeff (i38CubicCofactorData 2) j at h
    rw [i38_jet_model_coeff_sub,h,sub_self]
  · intro j hj
    have h:=i38_cubic_cofactor_3_short_checked ⟨j.val,hj⟩
    change MonicCoefficientModel.coeff (i38CubicCofactorBank 3) j=
      MonicCoefficientModel.coeff (i38CubicCofactorData 3) j at h
    rw [i38_jet_model_coeff_sub,h,sub_self]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
