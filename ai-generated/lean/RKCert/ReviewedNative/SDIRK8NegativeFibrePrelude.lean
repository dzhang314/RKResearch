module

public import RKCert.ReviewedNative.SDIRK8NegativeFibreData
public import RKCert.ReviewedNative.SDIRK8NegativeRepeatedProjection
public import RKCert.ReviewedNative.SDIRK8NegativeLiteralTraceCircuit
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open Polynomial IntegerPolyRootReplay NativePencilProjection RegularClock.FrontClock.Split337
open scoped Polynomial

abbrev NegativeResidue := ZMod 1213
local instance : Fact (Nat.Prime 1213) := ⟨by norm_num⟩
local notation "val" => IntegerPolyRootReplay.eval

noncomputable def negativeDiagonalPoly : ZPoly := val negativeProjectionData (X:ZPoly)
noncomputable def negativeCarrierPoly : TPoly := tensorPolynomial carrierData
def negativeCarrierLead : ZP := carrierData.getD 6 []

def negativeDiagonalFactors : List ZP :=
  List.ofFn (fun i=> (negativeFibreData i).modulus)

def negativeFactorProduct : ZP :=
  (negativeDiagonalFactors.foldr IntegerPolyRootReplay.mul [negativeFibreLeading])

theorem negative_factor_check :
    SmallResidue.reduceCoeffs 1213 negativeProjectionData=
      SmallResidue.reduceCoeffs 1213 negativeFactorProduct := by decide

theorem negative_diagonal_has_fibre {K : Type*} [Field K] (g : K)
    (ch : ((1213:ℤ):K)=0) (r0 : val negativeProjectionData g=0) :
    ∃ i : Fin 8, val (negativeFibreData i).modulus g=0 := by
  have neg : (negativeFibreLeading:K)≠0 := by
    intro z
    have q : (122:K)*(negativeFibreLeading:K)-(35:K)*((1213:ℤ):K)=1 := by
      norm_num [negativeFibreLeading]
    rw [z,ch,mul_zero,mul_zero,sub_zero] at q
    exact zero_ne_one q
  have v := SmallResidue.eval_coefficients 1213 ch negativeProjectionData g
  rw [negative_factor_check,SmallResidue.eval_coefficients 1213 ch negativeFactorProduct,r0] at v
  have product (l : List ZP) :
      val (l.foldr IntegerPolyRootReplay.mul [negativeFibreLeading]) g=
        (l.map (fun a=>val a g)).prod*(negativeFibreLeading:K) := by
    induction l with
    | nil => simp only [List.foldr_nil,List.map_nil,List.prod_nil,one_mul,
        IntegerPolyRootReplay.eval,mul_zero,add_zero]
    | cons a l ih =>
      rw [List.foldr_cons,IntegerPolyRootReplay.eval_mul,ih,List.map_cons,List.prod_cons,mul_assoc]
  rw [negativeFactorProduct,product] at v
  have any := (List.prod_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_right neg))
  obtain ⟨f,hf,z⟩ := List.mem_map.mp any
  unfold negativeDiagonalFactors at hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  exact ⟨i,z⟩

theorem negative_carrier_poly_degree : negativeCarrierPoly.natDegree≤6 := by
  exact (tensorPolynomial_degree carrierData).trans (by decide)

theorem negative_carrier_coeff :
    negativeCarrierPoly.coeff 6=val negativeCarrierLead (X:ZPoly) :=
  tensorPolynomial_coeff carrierData 6

theorem negative_carrier_read {K : Type*} [Field K] (g u : K) :
    tEval g u negativeCarrierPoly=carrier g u := tensorPolynomial_read g u carrierData

theorem negative_projection_poly_read {K : Type*} [Field K] (g : K) :
    zEval g negativeDiagonalPoly=val negativeProjectionData g := by
  have hx : zEval g (X:ZPoly)=g := eval₂_X _ _
  rw [negativeDiagonalPoly,Kronecker.map_horner,hx]

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
