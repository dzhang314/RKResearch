module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointTailShape
public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointPair
public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointMoments

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 575000
variable {R : Type*} [CommRing R]

theorem WordAdjointShape.pair_input {c a b : R} {k : Word}
    (H : WordAdjointShape c a b k) (v : Site→R) :
    rawWordPair c a b v k=
      (∑ d ∈ Finset.range (rawWordGrade k+1),
        H.nominal d*rawMoment (rawY c a b) (rawW c a b) v d)+
      ∑ d ∈ Finset.range (rawWordGrade k-1),
        H.defectIn d*rawMoment (rawY c a b) (rawU c a b) v d := by
  simp only [rawWordPair,wordInput,H.input,rawPair_add,rawPair_series]

theorem WordAdjointShape.pair_output {c a b : R} {k : Word}
    (H : WordAdjointShape c a b k) (v : Site→R) :
    rawPair (fun j=>wordTarget c a b j k) v=
      (∑ d ∈ Finset.range (rawWordGrade k+1),
        H.nominal d*Ring.inverse ((d+1:ℕ):R)*rawMoment (rawY c a b) (rawW c a b) v (d+1))+
      (∑ d ∈ Finset.range (rawWordGrade k),
        H.defectOut d*rawMoment (rawY c a b) (rawU c a b) v d)+
      H.jacobiGain*rawPair (fun j=>rawW c a b j*jacobiJ (rawY c a b j)) v := by
  simp only [wordTarget,H.output,rawPair_add,rawPair_primitiveSeries,rawPair_series,rawPair_smul_fun]

/-- Forward raw adjoint minus the true scalar primitive. -/
def forwardPowerGap (c a b : R) (i : ℕ) (j : Site) : R :=
  rawTransact (actualK c a b) (fun k=>(rawClock c a b k)^i) j-
    Ring.inverse ((i+1:ℕ):R)*(rawClock c a b j)^(i+1)

section Actual
variable (ρ : R→+*F) [IsLocalHom ρ] (c a b : R)
variable (hp : (decic R).eval c=0) (hc : ρ c=2) (ha : ρ a=11) (hb : ρ b=20)
variable (hRoot : (headQuadratic c).eval a=0) (hOther : b=headSum c-a)
include ρ hp hc ha hb hRoot hOther

/-- True raw transpose lowers the forward annihilator filtration by one,
on all its needed grades. -/
theorem actual_rawTransact_ann (j : ℕ) (hj : j≤4) (v : Site→R)
    (hv : rawAnn c a b (j+1) v) :
    rawAnn c a b j (rawTransact (actualK c a b) v) := by
  apply (actual_ann_iff_graded_words ρ c a b hc ha hb j hj _).2
  intro k hk
  rw [actual_pair_transpose_word ρ c a b hp hc ha hb hRoot hOther]
  let H := actualAdjointShape ρ c a b hc ha hb k
  rw [H.pair_output]
  have nom : (∑ d ∈ Finset.range (rawWordGrade k+1),
      H.nominal d*Ring.inverse ((d+1:ℕ):R)*rawMoment (rawY c a b) (rawW c a b) v (d+1))=0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hD := Finset.mem_range.mp hd
    rw [hv.1 (d+1) (by omega),mul_zero]
  have defO : (∑ d ∈ Finset.range (rawWordGrade k),
      H.defectOut d*rawMoment (rawY c a b) (rawU c a b) v d)=0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hD := Finset.mem_range.mp hd
    rw [hv.2 d (by omega),mul_zero]
  have jac : H.jacobiGain*rawPair (fun z=>rawW c a b z*jacobiJ (rawY c a b z)) v=0 := by
    by_cases hg : rawWordGrade k=4
    · have hvJ : rawPair (fun z=>rawW c a b z*jacobiJ (rawY c a b z)) v=0 := by
        simp only [jacobi_as_series,rawPair_series]
        apply Finset.sum_eq_zero
        intro d hd
        have hD := Finset.mem_range.mp hd
        rw [hv.1 d (by omega),mul_zero]
      rw [hvJ,mul_zero]
    · rw [H.gainGrade hg,zero_mul]
  rw [nom,defO,jac,zero_add,add_zero]

/-- Exact beta and Jacobi accounting for all mixed physical moment gaps.
No order property of the tableau is assumed. -/
theorem actual_forwardPowerGap_ann (i j : ℕ) (hi : 0 < i) (hj : j≤4)
    (hij : i+j≤8) : rawAnn c a b j (forwardPowerGap c a b i) := by
  apply (actual_ann_iff_graded_words ρ c a b hc ha hb j hj _).2
  intro k hk
  let H := actualAdjointShape ρ c a b hc ha hb k
  let v : Site→R := fun z=>(rawClock c a b z)^i
  let z : Site→R := fun z=>(rawClock c a b z)^(i+1)
  let s := Ring.inverse ((i+1:ℕ):R)
  change rawPair (fun j=>wordInput c a b j k)
    (fun j=>rawTransact (actualK c a b) v j-s*z j)=0
  rw [rawPair_sub_right,rawPair_scale_right]
  change rawWordPair c a b (rawTransact (actualK c a b) v) k-
    s*rawWordPair c a b z k=0
  rw [actual_pair_transpose_word ρ c a b hp hc ha hb hRoot hOther,
    H.pair_output,H.pair_input]
  have inZ : (∑ d ∈ Finset.range (rawWordGrade k-1),
      H.defectIn d*rawMoment (rawY c a b) (rawU c a b) z d)=0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hD := Finset.mem_range.mp hd
    change H.defectIn d*actualCofactorMixed c a b d (i+1)=0
    rw [actual_cofactor_mixed_zero ρ c a b hp hc ha hb _ _ (by omega),mul_zero]
  have outZ : (∑ d ∈ Finset.range (rawWordGrade k),
      H.defectOut d*rawMoment (rawY c a b) (rawU c a b) v d)=0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hD := Finset.mem_range.mp hd
    change H.defectOut d*actualCofactorMixed c a b d i=0
    rw [actual_cofactor_mixed_zero ρ c a b hp hc ha hb _ _ (by omega),mul_zero]
  have outJ : H.jacobiGain*rawPair (fun t=>rawW c a b t*jacobiJ (rawY c a b t)) v=0 := by
    by_cases hg : rawWordGrade k=4
    · change H.jacobiGain*actualJacobiMixed c a b i=0
      rw [actual_jacobi_mixed_zero ρ c a b hp hc ha hb _ hi (by omega),mul_zero]
    · rw [H.gainGrade hg,zero_mul]
  rw [inZ,outZ,outJ,add_zero,add_zero,add_zero]
  apply sub_eq_zero.mpr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hD := Finset.mem_range.mp hd
  have hβ := actual_beta_pair ρ c a b hp hc ha hb d i hi (by omega)
  change H.nominal d*Ring.inverse ((d+1:ℕ):R)*actualScoreMixed c a b (d+1) i=
    s*(H.nominal d*actualScoreMixed c a b d (i+1))
  unfold s
  linear_combination H.nominal d*hβ

end Actual
end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_rawTransact_ann
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_forwardPowerGap_ann
