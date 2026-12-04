module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeResidueColumns
public import RKCert.ReviewedNative.NativePencilResidueBridge
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open RKResearch Polynomial IntegerPolyRootReplay BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337
open scoped Polynomial

local notation "val" => IntegerPolyRootReplay.eval
local instance : Fact (Nat.Prime 1213) := ⟨by norm_num⟩

private theorem cast_eval_coeff (p : ZP) (i : ℕ) :
    (val p (X:ZPoly)).coeff i=p.getD i 0 := by
  induction p generalizing i with
  | nil => rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil]
  | cons a p ih =>
    have ca : (a:ZPoly)=C a := (Polynomial.C_eq_intCast (R:=ℤ) a).symm
    cases i with
    | zero => rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,
        add_zero,List.getD_cons_zero]
    | succ j =>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih j

private theorem negative_diagonal_leading :
    (negativeDiagonalPoly.leadingCoeff:NegativeResidue)≠0 := by
  have h : negativeDiagonalPoly.natDegree≤70 := by
    exact (Kronecker.horner_degree (R:=ℤ) negativeProjectionData).trans (by decide)
  have c : negativeDiagonalPoly.coeff 70≠0 := by
    rw [negativeDiagonalPoly,cast_eval_coeff]
    decide
  rw [←coeff_natDegree,natDegree_eq_of_le_of_coeff_ne_zero h c,negativeDiagonalPoly,cast_eval_coeff]
  decide

/-- Uniform modular lift of the one degree-70 inverse payment. No reduction map for the actual coefficient field is used. -/
theorem negative_repeated_incompatible_via_whole {K : Type*} [Field K] [CharZero K]
    (payment : WholeNegativePayment)
    (g u : K) (R0 : val negativeProjectionData g=0) (D0 : carrier g u=0) :
    negativeTrace g u≠0 := by
  let E := AlgebraicClosure NegativeResidue
  have ch : ((1213:ℤ):E)=0 := by
    have hz : ((1213:ℤ):NegativeResidue)=0 := by decide
    have q := congrArg (algebraMap NegativeResidue E) hz
    simpa only [map_intCast,map_zero] using q
  have lead : (Int.castRingHom E) negativeDiagonalPoly.leadingCoeff≠0 := by
    change (negativeDiagonalPoly.leadingCoeff:E)≠0
    intro h
    apply negative_diagonal_leading
    apply (algebraMap NegativeResidue E).injective
    rw [map_intCast,map_zero]
    exact h
  have finite := residue_projection_coprime (k:=E) negativeDiagonalPoly negativeCarrierPoly
    negativeTracePoly 6 negativeTracePoly.natDegree negative_carrier_poly_degree le_rfl (by
      intro x hr
      rw [negative_projection_poly_read] at hr
      have root := whole_diagonal_root x ch hr
      refine ⟨?_,?_⟩
      · have hx : zEval x (X:ZPoly)=x := eval₂_X _ _
        rw [negative_carrier_coeff,Kronecker.map_horner,hx]
        exact wholeNegativeFibre.leading_ne_zero 1213 ch negativeCarrierLead whole_leading_check x root
      · intro y h
        rw [negative_carrier_read] at h
        rw [negativeTracePoly,pencil_circuit_read]
        have outer := whole_monic_opening_root x y ch root h
        have q := payment x y (show RootCondition wholeNegativeModuli x y from ⟨ch,root,outer⟩)
        intro bad
        rw [bad,mul_zero] at q
        exact zero_ne_one q)
  have nz := projected_value_ne_zero (Int.castRingHom E) negativeDiagonalPoly lead negativeCarrierPoly
    negativeTracePoly 6 negativeTracePoly.natDegree negative_carrier_poly_degree le_rfl
    (Or.inl (by decide)) finite g u ((negative_projection_poly_read g).trans R0)
      ((negative_carrier_read g u).trans D0)
  rwa [negative_trace_poly_read] at nz

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
