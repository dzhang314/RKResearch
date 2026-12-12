module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ReducedQShortFormula
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueGateJoin
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap

@[expose] public section

/-! Read the clipped triangular undo in an ordinary polynomial
ring and then extract just coefficients below the quotient cut.
Only the affine rear is written explicitly; no model arithmetic
or determinant is reduced. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicQPolyRear : I38ResidueCubic[X] :=
  C 1+C (i38CubicD^2)*X

noncomputable def i38CubicQPolyG : I38ResidueCubic[X] :=
  i38JetPoly (RingHom.id I38ResidueCubic) i38CubicTimeDiagonal

noncomputable def i38CubicQPolyR (i : Fin 4) : I38ResidueCubic[X] :=
  i38JetPoly (RingHom.id I38ResidueCubic) (i38CubicCofactorData i)

noncomputable def i38CubicQPoly (i : Fin 4) : I38ResidueCubic[X] :=
  reducedCofactors i38CubicQPolyG (C 559) i38CubicQPolyRear i38CubicQPolyR i

private theorem i38_cubic_q_poly_rear_at_mk :
    i38JetMk I38ResidueCubic 4 i38CubicQPolyRear=
      i38JetMap (RingHom.id I38ResidueCubic) 4 i38CubicTimeRear := by
  let f:=RingHom.id I38ResidueCubic
  let m:=i38JetMk I38ResidueCubic 4
  let μ:=i38JetMap f 4
  have dc : μ (constant (i38CubicD^2))=m (C (i38CubicD^2)) := by
    change i38JetMap f 4 (constant (i38CubicD^2))=_
    rw [i38JetMap,i38_jet_lift_const,RingHom.comp_apply,RingHom.comp_apply] <;> rfl
  have mc : μ generator=m X := by
    change i38JetMap f 4 generator=_
    rw [i38JetMap,i38_jet_lift_gen]
  change m i38CubicQPolyRear=μ i38CubicTimeRear
  simp only [i38CubicQPolyRear,i38CubicTimeRear,map_add,map_mul,C_1,map_one,dc,mc]

theorem i38_cubic_q_poly_read (i : Fin 4) (j : Fin 5) :
    MonicCoefficientModel.coeff (reducedCofactors i38CubicTimeDiagonal (559:I38CubicTime 4)
      i38CubicTimeRear i38CubicCofactorData i) j=(i38CubicQPoly i).coeff j.val := by
  let f:=RingHom.id I38ResidueCubic
  let m:=i38JetMk I38ResidueCubic 4
  let μ:=i38JetMap f 4
  let q:=reducedCofactors i38CubicTimeDiagonal (559:I38CubicTime 4)
      i38CubicTimeRear i38CubicCofactorData i
  have g : m i38CubicQPolyG=μ i38CubicTimeDiagonal :=
    (i38_jet_map_read f 4 i38CubicTimeDiagonal).symm
  have r (k : Fin 4) : m (i38CubicQPolyR k)=μ (i38CubicCofactorData k) :=
    (i38_jet_map_read f 4 _).symm
  have u : m (C (559:I38ResidueCubic))=μ (559:I38CubicTime 4) := by
    simp only [map_ofNat]
  have e : m (i38CubicQPoly i)=μ q := by
    change m (reducedCofactors i38CubicQPolyG (C 559) i38CubicQPolyRear i38CubicQPolyR i)=
      μ (reducedCofactors i38CubicTimeDiagonal (559:I38CubicTime 4)
        i38CubicTimeRear i38CubicCofactorData i)
    rw [reduced_cofactors_map m,reduced_cofactors_map μ,g,u,i38_cubic_q_poly_rear_at_mk]
    exact congrArg (fun t=>reducedCofactors (μ i38CubicTimeDiagonal) (μ 559)
      (μ i38CubicTimeRear) t i) (funext r)
  exact (i38_jet_map_coeff f 4 _ q e j).symm

theorem i38_cubic_q_poly_front_Xsq (i : Fin 2) :
    (X:I38ResidueCubic[X])^2∣i38CubicQPolyR (i.castLE (by decide : 2≤4)) := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  let k' : Fin 5:=⟨k,lt_trans hk (by decide : 2<5)⟩
  change (i38JetPoly (RingHom.id I38ResidueCubic)
    (i38CubicCofactorData (i.castLE (by decide : 2≤4)))).coeff k'.val=0
  rw [i38_jet_poly_coeff]
  exact i38_cubic_front_cofactor_initials i k' hk

theorem i38_cubic_rear_guard_order :
    I38TimeOrder 2 (rearGuard i38CubicTimeRear) := by
  let f:=RingHom.id I38ResidueCubic
  let m:=i38JetMk I38ResidueCubic 4
  let μ:=i38JetMap f 4
  have e : m (rearGuard i38CubicQPolyRear)=μ (rearGuard i38CubicTimeRear) := by
    have hm : m i38CubicQPolyRear=μ i38CubicTimeRear := i38_cubic_q_poly_rear_at_mk
    simp only [rearGuard,map_mul,map_pow,map_sub,map_one,map_ofNat,hm]
  have h : (X:I38ResidueCubic[X])^2∣rearGuard i38CubicQPolyRear := by
    refine ⟨i38CubicQPolyRear^3*C ((i38CubicD^2)^2)*(i38CubicQPolyRear-2),?_⟩
    exact i38_rear_guard_affine (i38CubicD^2)
  intro j hj
  exact (i38_jet_map_coeff f 4 _ _ e j).symm.trans (X_pow_dvd_iff.mp h j.val hj)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
