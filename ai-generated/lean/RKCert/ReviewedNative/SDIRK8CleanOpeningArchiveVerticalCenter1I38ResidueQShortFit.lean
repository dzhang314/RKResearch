module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueQPolynomialRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueQShortScalars
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Glue the seven independently checked scalar stencils to the
exact stock reduced-q coefficients. The last theorem uses the
literal normalized-column fit, not any historical numerical
cofactor assumption about the lifted path. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open scoped BigOperators

local instance : Fact (1<1031) := ⟨by decide⟩

private theorem i38_cubic_q_poly_g_read (k : ℕ) (hk : k<5) :
    i38CubicQPolyG.coeff k=i38CubicQGSlot k := by
  let j : Fin 5:=⟨k,hk⟩
  change (i38JetPoly (RingHom.id I38ResidueCubic) i38CubicTimeDiagonal).coeff j.val=_
  rw [i38_jet_poly_coeff,RingHom.id_apply,i38CubicTimeDiagonal,i38CubicTimeData,coeff_ofCoeffs] <;> rfl

private theorem i38_cubic_q_poly_r_read (i : Fin 4) (k : ℕ) (hk : k<5) :
    (i38CubicQPolyR i).coeff k=i38CubicQRSlot i k := by
  let j : Fin 5:=⟨k,hk⟩
  change (i38JetPoly (RingHom.id I38ResidueCubic) (i38CubicCofactorData i)).coeff j.val=_
  rw [i38_jet_poly_coeff,RingHom.id_apply,i38CubicCofactorData,i38CubicTimeData,coeff_ofCoeffs] <;> rfl

private theorem i38_cubic_q1_sum (j : Fin 3) :
    (∑ k∈Finset.range (j.val+1),i38CubicQGSlot k*i38CubicQFrontLinear (j.val-k))=
      i38CubicQ1Short j := by
  let w (n k : ℕ):=i38CubicQGSlot k*i38CubicQFrontLinear (n-k)
  fin_cases j
  · change (∑ k∈Finset.range 1,w 0 k)=i38CubicQ1Short 0
    rw [Finset.sum_range_one] <;> rfl
  · change (∑ k∈Finset.range (1+1),w 1 k)=i38CubicQ1Short 1
    rw [Finset.sum_range_succ (w 1) 1,Finset.sum_range_one] <;> rfl
  · change (∑ k∈Finset.range (2+1),w 2 k)=i38CubicQ1Short 2
    rw [Finset.sum_range_succ (w 2) 2,Finset.sum_range_succ (w 2) 1,
      Finset.sum_range_one] <;> rfl

private theorem i38_cubic_q_poly_zero (j : Fin 3) :
    (i38CubicQPoly 0).coeff (j.val+2)=MonicCoefficientModel.coeff (i38CubicDeckQ 0) j := by
  change (reducedCofactors i38CubicQPolyG (C 559) i38CubicQPolyRear i38CubicQPolyR 0).coeff
    (j.val+2)=_
  rw [i38_reduced_q0_projection,i38_cubic_q_poly_r_read]
  · exact i38_cubic_q0_short_checked j
  · have hj:=j.isLt
    omega

private theorem i38_cubic_q_poly_one (j : Fin 3) :
    (i38CubicQPoly 1).coeff (j.val+2)=MonicCoefficientModel.coeff (i38CubicDeckQ 1) j := by
  have z₀ : (X:I38ResidueCubic[X])^2∣i38CubicQPolyR 0 := i38_cubic_q_poly_front_Xsq 0
  have z₁ : (X:I38ResidueCubic[X])^2∣i38CubicQPolyR 1 := i38_cubic_q_poly_front_Xsq 1
  change (reducedCofactors i38CubicQPolyG (C 559) i38CubicQPolyRear i38CubicQPolyR 1).coeff
    (j.val+2)=_
  rw [i38_reduced_q1_short_coeff _ _ _ _ z₀ z₁]
  have e :
      (∑ k∈Finset.range (j.val+1),i38CubicQPolyG.coeff k*
        (rearGuard (559:I38ResidueCubic)*(i38CubicQPolyR 1).coeff (j.val-k+2)+
          (3-(559:I38ResidueCubic))*(i38CubicQPolyR 0).coeff (j.val-k+2)))=
      ∑ k∈Finset.range (j.val+1),i38CubicQGSlot k*i38CubicQFrontLinear (j.val-k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have h:=j.isLt
    have klt:=Finset.mem_range.mp hk
    have rlt : j.val-k+2<5 := by omega
    have glt : k<5 := by omega
    simp only [i38_cubic_q_poly_g_read k glt,i38_cubic_q_poly_r_read 1 _ rlt,
      i38_cubic_q_poly_r_read 0 _ rlt,i38_cubic_q_short_front_multipliers.1,
      i38_cubic_q_short_front_multipliers.2,i38CubicQFrontLinear]
  exact e.trans ((i38_cubic_q1_sum j).trans (i38_cubic_q1_short_checked j))

private theorem i38_cubic_q_poly_two :
    (i38CubicQPoly 2).coeff 2=MonicCoefficientModel.coeff (i38CubicDeckQ 2) (0:Fin 3) := by
  have z₀ : (X:I38ResidueCubic[X])^2∣i38CubicQPolyR 0 := i38_cubic_q_poly_front_Xsq 0
  have h:=i38_reduced_q2_second_coeff i38CubicQPolyG (559:I38ResidueCubic)
    (i38CubicD^2) i38CubicQPolyR z₀
  change (i38CubicQPoly 2).coeff 2=i38CubicQPolyG.coeff 0*
    (-(i38CubicD^2)^2*(i38CubicQPolyR 2).coeff 0+2*(i38CubicQPolyR 0).coeff 2) at h
  rw [h,i38_cubic_q_poly_g_read 0 (by decide),
    i38_cubic_q_poly_r_read 2 0 (by decide),i38_cubic_q_poly_r_read 0 2 (by decide)]
  exact i38_cubic_q2_short_checked

theorem i38_cubic_stock_q012_short_fit
    (fit : ∀i,normalized i38CubicTimeDiagonal (559:I38CubicTime 4) i38CubicTimeRear i=
      i38CubicNormalizedData i) :
    (∀j : Fin 3,MonicCoefficientModel.coeff (i38CubicTimeRawQ 0)
      ⟨j.val+2,by have h:=j.isLt; omega⟩=MonicCoefficientModel.coeff (i38CubicDeckQ 0) j) ∧
      (∀j : Fin 3,MonicCoefficientModel.coeff (i38CubicTimeRawQ 1)
        ⟨j.val+2,by have h:=j.isLt; omega⟩=MonicCoefficientModel.coeff (i38CubicDeckQ 1) j) ∧
      MonicCoefficientModel.coeff (i38CubicTimeRawQ 2) (2:Fin 5)=
        MonicCoefficientModel.coeff (i38CubicDeckQ 2) (0:Fin 3) := by
  have e:=i38_cubic_q012_with_stock_columns fit i38_cubic_rear_guard_order
  let P:=reducedCofactors i38CubicTimeDiagonal (559:I38CubicTime 4)
      i38CubicTimeRear i38CubicCofactorData
  change i38CubicTimeRawQ 0=P 0 ∧ i38CubicTimeRawQ 1=P 1 ∧ i38CubicTimeRawQ 2=P 2 at e
  refine ⟨?_,?_,?_⟩
  · intro j
    let k : Fin 5:=⟨j.val+2,by have h:=j.isLt; omega⟩
    change MonicCoefficientModel.coeff (i38CubicTimeRawQ 0) k=_
    rw [e.1]
    exact (i38_cubic_q_poly_read 0 k).trans (i38_cubic_q_poly_zero j)
  · intro j
    let k : Fin 5:=⟨j.val+2,by have h:=j.isLt; omega⟩
    change MonicCoefficientModel.coeff (i38CubicTimeRawQ 1) k=_
    rw [e.2.1]
    exact (i38_cubic_q_poly_read 1 k).trans (i38_cubic_q_poly_one j)
  · rw [e.2.2]
    exact (i38_cubic_q_poly_read 2 (2:Fin 5)).trans i38_cubic_q_poly_two

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
