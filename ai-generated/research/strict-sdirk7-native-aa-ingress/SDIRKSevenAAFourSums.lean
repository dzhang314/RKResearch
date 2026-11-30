module

public import SDIRKSevenAAWProjection
public import SDIRKSevenAAQuadraticNorm

@[expose] public section

/-! # Standard-only actual elimination given two finite units -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.CoefficientResultant
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def aaSmallSum (s : K) : Prop := s=0 ∨ s=1 ∨ s=3 ∨ s=4

def aaWDen (s z : K) : K := cubicFiberMinor (aaSymQ s z) (aaSymBare s z)

def aaWNum (s z : K) : K := cubicFiberNumerator (aaSymQ s z) (aaSymBare s z)

structure AAFourSumUnits (s z : K) : Prop where
  denominator : aaWDen s z≠0
  rawNorm : aaRawQuadraticNorm z (-(aaWNum s z/aaWDen s z)) s≠0

/-- The finite input is just two units at each exact retained horizon,
not an assumption on a real method or on modular reduction of its clocks. -/
def AAFourSumCertificate (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ s z : K, aaSmallSum s → z≠0 → aaProjectionF s z=0 → AAFourSumUnits s z

theorem aa_small_sums_false_of_units {z u v : K} (point : AAAlgebraicPoint z u v)
    (hs : aaSmallSum (u+v))
    (identity : ∀ s h : K, cubicBezoutDet (aaSymQ s h) (aaSymBare s h)=
      (aaProjectionFScale:K)*h^4*aaProjectionF s h)
    (certificate : AAFourSumCertificate K) : False := by
  have projection := aa_w_projection_zero_of_identity point identity
  have units := certificate (u+v) z hs point.z0 projection
  have W : u*v=aaWNum (u+v) z/aaWDen (u+v) z := by
    apply (eq_div_iff units.denominator).mpr
    rw [mul_comm (u*v)]
    exact aa_w_product_numerator point
  have hz := aa_raw_norm_zero_of_contact point.D
  rw [W] at hz
  exact units.rawNorm hz

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- No exceptional-sum A/A method in the stated literal visible,
all-live chart, conditional only on the exact identity and unit inputs. -/
theorem no_actual_AA_four_sum_of_units
    (identity : ∀ s h : K, cubicBezoutDet (aaSymQ s h) (aaSymBare s h)=
      (aaProjectionFScale:K)*h^4*aaProjectionF s h)
    (certificate : AAFourSumCertificate K)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2)
    (hs : aaSmallSum (frontFirstGap γ A+rearFirstGap γ A)) : False := by
  obtain ⟨point,_⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr
    f1 f2 r6 r5 u1 u2 v1 v2
  exact aa_small_sums_false_of_units point hs identity certificate

#print axioms aa_small_sums_false_of_units
#print axioms no_actual_AA_four_sum_of_units

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
