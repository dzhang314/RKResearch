module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueShortPath
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResiduePowers567
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4Forms
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueQShortScalars
public import RKCert.ReviewedNative.ValuationTimeJetThreeSlotOps

@[expose] public section

/-! Reuse the paid G powers in the three-slot clock model.
Both literal right-pair vectors then read only its compact
coefficients. No new closed arithmetic is performed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel ArchiveQ0.ExteriorPencil

local instance : Fact (1<1031) := ⟨by decide⟩

noncomputable def i38CubicShortPower (k : Fin 8) : I38CubicTime 2 :=
  i38CubicTimeData 2 (i38ResidueReplayGPower.getD k.val [])

theorem i38_cubic_short_power_read (k : Fin 8) :
    i38CubicShortG^k.val=i38CubicShortPower k := by
  let A:=I38ResidueCubic
  let f : A→+*A:=RingHom.id A
  let H:=i38JetPoly f i38CubicTimeDiagonal
  let m:=i38JetMk A 2
  let μ:=i38JetMap f 2
  have g : m H=μ i38CubicShortG := by
    have fit (j : Fin 3) : f (H.coeff j.val)=f (MonicCoefficientModel.coeff i38CubicShortG j) := by
      let k' : Fin 5:=⟨j.val,lt_trans j.isLt (by decide : 3<5)⟩
      have e:=i38_jet_poly_coeff f i38CubicTimeDiagonal k'
      change H.coeff j.val=MonicCoefficientModel.coeff i38CubicTimeDiagonal k' at e
      change H.coeff j.val=MonicCoefficientModel.coeff i38CubicShortG j
      rw [e]
      simp only [i38CubicTimeDiagonal,i38CubicShortG,i38CubicTimeData,coeff_ofCoeffs] <;> rfl
    have hm:=i38_jet_mk_of_coeff f f H i38CubicShortG fit
    change m (H.map (RingHom.id A))=μ i38CubicShortG at hm
    rw [Polynomial.map_id] at hm
    exact hm
  have img : m (H^k.val)=μ (i38CubicShortG^k.val) := by rw [map_pow,map_pow,g]
  apply Model.eq_fields
  intro j
  let k' : Fin 5:=⟨j.val,lt_trans j.isLt (by decide : 3<5)⟩
  have c:=i38_jet_map_coeff f 2 (H^k.val) (i38CubicShortG^k.val) img j
  change (H^k.val).coeff j.val=MonicCoefficientModel.coeff (i38CubicShortG^k.val) j at c
  rw [←c]
  have h:=i38_cubic_time_power_coeff f k k'
  change (H^k.val).coeff j.val=i38CubicPack
    ((i38ResidueReplayGPower.getD k.val []).getD j.val i38CubicDataZero) at h
  rw [i38CubicShortPower,i38CubicTimeData,coeff_ofCoeffs]
  exact h

noncomputable def i38CubicShortBump : I38CubicTime 2 :=
  constant (i38CubicD^2)*generator

noncomputable def i38CubicP4Rear : Vectors (I38CubicTime 2) :=
  let G:=i38CubicShortG
  let g₂:=i38CubicShortPower 2
  let g₃:=i38CubicShortPower 3
  let w:=i38CubicShortBump
  ![-2*g₃*w-4*g₃*w^2,-2*g₂-2*g₂*w+6*g₂*w^2,2*G+4*G*w,-2*w^2]

theorem i38_cubic_p4_compact_rear :
    historicalForms i38CubicShortG i38CubicShortV (0:I38CubicTime 2) (0:I38CubicTime 2) false=
      i38CubicP4Rear := by
  let w:=i38CubicShortBump
  have hn : w^3=0 := by
    rw [show w=constant (i38CubicD^2)*generator from rfl,mul_pow,i38_jet3_generator_nil,mul_zero]
  change historicalForms i38CubicShortG (1+w) (0:I38CubicTime 2) (0:I38CubicTime 2) false=_
  rw [i38_p4_affine_rear_form _ _ _ _ hn]
  have e₂ : i38CubicShortG^2=i38CubicShortPower 2 := i38_cubic_short_power_read 2
  have e₃ : i38CubicShortG^3=i38CubicShortPower 3 := i38_cubic_short_power_read 3
  simp only [i38DeckRearForm,e₂,e₃] <;> rfl

noncomputable def i38CubicP4Front (b : Bool) : Vectors (I38CubicTime 2) :=
  let g:=i38CubicShortG
  let g₂:=i38CubicShortPower 2
  let g₃:=i38CubicShortPower 3
  let c₀:=i38DeckFrontA0 (559:I38CubicTime 2)
  let c₁:=i38DeckFrontA1 (559:I38CubicTime 2)
  let c₂:=i38DeckFrontA2 (559:I38CubicTime 2)
  let n:=i38CubicDeckQ 1
  let d:=i38CubicDeckQ 0
  if b then ![-c₀*n*g₂,c₀*d*g₂-c₁*n*g,2*c₁*d*g-c₂*n,3*c₂*d]
  else ![-c₀*g₃,(c₀-c₁)*g₂,(c₁-c₂)*g,c₂]

theorem i38_cubic_p4_compact_front (b : Bool) :
    historicalForms i38CubicShortG (559:I38CubicTime 2) (i38CubicDeckQ 1) (i38CubicDeckQ 0) b=
      i38CubicP4Front b := by
  rw [i38_p4_front_form]
  have e₂ : i38CubicShortG^2=i38CubicShortPower 2 := i38_cubic_short_power_read 2
  have e₃ : i38CubicShortG^3=i38CubicShortPower 3 := i38_cubic_short_power_read 3
  cases b <;> simp only [i38DeckFrontForm,i38CubicP4Front,e₂,e₃,ite_true,Bool.false_eq_true,ite_false]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
