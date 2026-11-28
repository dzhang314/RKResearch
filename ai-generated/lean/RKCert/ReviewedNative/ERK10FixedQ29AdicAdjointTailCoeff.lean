module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointShape

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 180000
variable {R : Type*} [CommRing R]

def basisCubicTape (c t u : R) : List R :=
  [-c*t*u,c*t+c*u+t*u,-(c+t+u),1]

def defZCoeff (c a b : R) (n : ℕ) : R :=
  datumQZ c a b a*((a-c)*(a-b)*(a-26))⁻¹ʳ*wordTape (basisCubicTape c b 26) n+
  datumQZ c a b b*((b-c)*(b-a)*(b-26))⁻¹ʳ*wordTape (basisCubicTape c a 26) n+
  datumQZ c a b 26*((26-c)*(26-a)*(26-b))⁻¹ʳ*wordTape (basisCubicTape c a b) n

def defGCoeff (c a b : R) (n : ℕ) : R :=
  (4:R)⁻¹ʳ*((if n=0 then 0 else wordTape (coeffZInput c a b) (n-1))-
    26*wordTape (coeffZInput c a b) n-defZCoeff c a b n)

theorem adjoint_nominalZ (c y : R) :
    powerSeries (wordTape (coeffZNominal c)) 5 y=scalarM c y := by
  simp [powerSeries,wordTape,coeffZNominal,Finset.sum_range_succ,scalarM]
  ring

theorem adjoint_inputZ (c a b y : R) :
    powerSeries (wordTape (coeffZInput c a b)) 3 y=
      -(y-c)*(headN0 c a b+headN1 c a b*y) := by
  simp [powerSeries,wordTape,coeffZInput,Finset.sum_range_succ]
  ring

theorem adjoint_primitiveZ (c y : R) (h2 : IsUnit (2:R)) (h4 : IsUnit (4:R)) :
    primitiveSeries (wordTape (coeffZNominal c)) 5 y=antiderivativeM c y := by
  have u2 := Ring.mul_inverse_cancel _ h2
  have u4 := Ring.mul_inverse_cancel _ h4
  apply h2.mul_left_cancel
  norm_num [primitiveSeries,wordTape,coeffZNominal,Finset.sum_range_succ,antiderivativeM]
  linear_combination c*y^4*(u2-u4)

theorem adjoint_primitiveG (c y : R) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h4 : IsUnit (4:R)) (h5 : IsUnit (5:R)) :
    4*primitiveSeries (wordTape (coeffGNominal c)) 5 y=
      (y-26)*scalarM c y-antiderivativeM c y := by
  let d := (26:R)
  let i2 := (2:R)⁻¹ʳ
  let i3 := (3:R)⁻¹ʳ
  have u2 := Ring.mul_inverse_cancel _ h2
  have u3 := Ring.mul_inverse_cancel _ h3
  have u4 := Ring.mul_inverse_cancel _ h4
  have u5 := Ring.mul_inverse_cancel _ h5
  norm_num [primitiveSeries,wordTape,coeffGNominal,Finset.sum_range_succ,antiderivativeM,scalarM]
  linear_combination y^5*u5-y^4*(26+3*c*(2:R)⁻¹ʳ)*u4+
    (-2*c*y^4+2*(3:R)⁻¹ʳ*(c^2+3*c*26)*y^3-26*c^2*(2*(2:R)⁻¹ʳ+1)*y^2)*u2+
    (c^2+2*c*26)*y^3*u3

theorem adjoint_outputZdefect (c a b y : R) :
    powerSeries (defZCoeff c a b) 4 y=caseQZ c a b y := by
  simp [powerSeries,defZCoeff,basisCubicTape,wordTape,Finset.sum_range_succ,caseQZ,basisQZ]
  ring

theorem adjoint_outputGdefect (c a b y : R) :
    powerSeries (defGCoeff c a b) 4 y=
      (4:R)⁻¹ʳ*((y-26)*powerSeries (wordTape (coeffZInput c a b)) 3 y-caseQZ c a b y) := by
  let Z := defZCoeff c a b
  have hz := adjoint_outputZdefect c a b y
  rw [←hz]
  simp [powerSeries,defGCoeff,coeffZInput,wordTape,Finset.sum_range_succ]
  ring

end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.adjoint_primitiveG
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.adjoint_outputGdefect
