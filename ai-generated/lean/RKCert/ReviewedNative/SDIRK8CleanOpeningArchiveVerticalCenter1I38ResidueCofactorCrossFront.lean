module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCofactorCrossData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueNormalizedWW
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCofactorClip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The three b/c pair minors starting at column zero;
only three slots are needed for pair 01. Each decision
uses two products of normalized column literals. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

def i38BCross {A : Type*} [CommRing A] (p q : Segre.Col A) : A :=
  p.b*q.c-p.c*q.b

theorem i38_det_bc_cross {A : Type*} [CommRing A] (p q r : Segre.Col A) :
    Segre.det p q r=p.a*i38BCross q r-q.a*i38BCross p r+r.a*i38BCross p q := by
  simp only [Segre.det,i38BCross]

noncomputable def i38CubicBCross (i j : Fin 4) : I38CubicTime 4 :=
  i38BCross (i38CubicNormalizedData i) (i38CubicNormalizedData j)

noncomputable def i38CubicCofactorCrossData (i : Fin 6) : I38CubicTime 4 :=
  i38CubicTimeData 4 (i38ResidueCofactorCross.getD i.val [])

theorem i38_cubic_cross01_short_checked (j : Fin 3) :
    let k : Fin 5:=⟨j.val,lt_trans j.isLt (by decide : 3<5)⟩
    MonicCoefficientModel.coeff (i38CubicBCross 0 1) k=
      MonicCoefficientModel.coeff (i38CubicCofactorCrossData 0) k := by
  fin_cases j <;> decide

theorem i38_cubic_cross01_tail :
    I38TimeOrder 3 (i38CubicBCross 0 1-i38CubicCofactorCrossData 0) := by
  intro j hj
  have h:=i38_cubic_cross01_short_checked ⟨j.val,hj⟩
  change MonicCoefficientModel.coeff (i38CubicBCross 0 1) j=
    MonicCoefficientModel.coeff (i38CubicCofactorCrossData 0) j at h
  rw [i38_jet_model_coeff_sub,h,sub_self]

theorem i38_cubic_cross02_checked : i38CubicBCross 0 2=i38CubicCofactorCrossData 1 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

theorem i38_cubic_cross03_checked : i38CubicBCross 0 3=i38CubicCofactorCrossData 2 := by
  apply Model.eq_fields
  intro j
  fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
