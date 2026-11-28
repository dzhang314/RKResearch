module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointTailCoeff

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 220000
variable {R : Type*} [CommRing R]

def wordAdjointShapeZ (c a b : R) (h2 : IsUnit (2:R)) (h4 : IsUnit (4:R))
    (ha : IsUnit a) (hd : IsUnit (2*b-c)) (hk : IsUnit (2*c-4*b)) :
    WordAdjointShape c a b 7 where
  nominal := wordTape (coeffZNominal c)
  defectIn := wordTape (coeffZInput c a b)
  defectOut := defZCoeff c a b
  jacobiGain := primitiveZGain c
  gainGrade := fun h=>(h rfl).elim
  input := by
    intro y w u
    change observerZ c a b y w u=w*powerSeries _ 5 y+u*powerSeries _ 3 y
    rw [adjoint_nominalZ,adjoint_inputZ,observerZ,headN_affine c a b y ha hd hk]
    ring
  output := by
    intro y w u
    change targetZ c a b y w u=w*primitiveSeries _ 5 y+
      u*powerSeries _ 4 y+w*primitiveZGain c*jacobiJ y
    rw [adjoint_primitiveZ c y h2 h4,adjoint_outputZdefect]
    unfold targetZ casePZ primitiveZGain
    ring

def wordAdjointShapeG (c a b : R) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h4 : IsUnit (4:R)) (h5 : IsUnit (5:R)) (ha : IsUnit a)
    (hd : IsUnit (2*b-c)) (hk : IsUnit (2*c-4*b)) :
    WordAdjointShape c a b 6 where
  nominal := wordTape (coeffGNominal c)
  defectIn := wordTape (coeffGInput c a)
  defectOut := defGCoeff c a b
  jacobiGain := -(4:R)⁻¹ʳ*primitiveZGain c
  gainGrade := fun h=>(h rfl).elim
  input := by
    intro y w u
    change observerG c a y w u=w*powerSeries _ 5 y+u*powerSeries _ 3 y
    simp [observerG,scalarL,powerSeries,wordTape,coeffGNominal,coeffGInput,Finset.sum_range_succ]
    ring
  output := by
    intro y w u
    change targetG c a b y w u=w*primitiveSeries _ 5 y+
      u*powerSeries _ 4 y+w*(-(4:R)⁻¹ʳ*primitiveZGain c)*jacobiJ y
    rw [adjoint_outputGdefect,adjoint_inputZ]
    have hN := headN_affine c a b y ha hd hk
    have h4' := Ring.mul_inverse_cancel _ h4
    have G := adjoint_primitiveG c y h2 h3 h4 h5
    have GP : primitiveSeries (wordTape (coeffGNominal c)) 5 y=
      (4:R)⁻¹ʳ*((y-26)*scalarM c y-antiderivativeM c y) := by
      rw [←G]
      rw [←mul_assoc,mul_comm ((4:R)⁻¹ʳ),h4',one_mul]
    rw [GP]
    unfold targetG targetZ observerZ casePZ primitiveZGain
    rw [hN]
    ring

section Actual
variable (ρ : R→+*F) [IsLocalHom ρ] (c a b : R)
variable (hc : ρ c=2) (ha : ρ a=11) (hb : ρ b=20)
include ρ hc ha hb

/-- All eight checked column decompositions in the actual residue chart. -/
def actualAdjointShape (k : Word) : WordAdjointShape c a b k := by
  have S := standard_paid ρ
  have A := actual_word_ann_units ρ c a b hc ha hb
  have h2 := S.1
  have h3 := S.2.1
  have h4 := S.2.2.1
  have uA := A.1
  have uD := A.2.1
  have uK := A.2.2.1
  have h5 : IsUnit (5:R) := IsUnit.of_map ρ _ (by rw [map_ofNat];decide +kernel)
  refine if h0e : k=0 then ?_ else ?_
  · subst k
    exact wordAdjointShape0 c a b
  refine if h1e : k=1 then ?_ else ?_
  · subst k
    exact wordAdjointShape1 c a b
  refine if h2e : k=2 then ?_ else ?_
  · subst k
    exact wordAdjointShape2 c a b
  refine if h3e : k=3 then ?_ else ?_
  · subst k
    exact wordAdjointShape3 c a b
  refine if h4e : k=4 then ?_ else ?_
  · subst k
    exact wordAdjointShape4 c a b
  refine if h5e : k=5 then ?_ else ?_
  · subst k
    exact wordAdjointShape5 c a b
  refine if h6e : k=6 then ?_ else ?_
  · subst k
    exact wordAdjointShapeG c a b h2 h3 h4 h5 uA uD uK
  have h0n : k.val≠0 := fun h=>h0e (Fin.ext h)
  have h1n : k.val≠1 := fun h=>h1e (Fin.ext h)
  have h2n : k.val≠2 := fun h=>h2e (Fin.ext h)
  have h3n : k.val≠3 := fun h=>h3e (Fin.ext h)
  have h4n : k.val≠4 := fun h=>h4e (Fin.ext h)
  have h5n : k.val≠5 := fun h=>h5e (Fin.ext h)
  have h6n : k.val≠6 := fun h=>h6e (Fin.ext h)
  have hk := k.isLt
  have he : k=7 := Fin.ext (by omega)
  subst k
  exact wordAdjointShapeZ c a b h2 h4 uA uD uK

end Actual
end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.adjoint_primitiveG
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.wordAdjointShapeG
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actualAdjointShape
