module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootLead
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootCarrier
public import RKCert.ReviewedNative.SDIRK8RegularNegativeColumnReducedPayment
public import RKCert.ReviewedNative.NativePencilResidueBridge
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open Polynomial IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337
open scoped Polynomial

local notation "val" => IntegerPolyRootReplay.eval
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

noncomputable def regularNegAxis : ZPoly := val regularDeflatedR (X:ZPoly)

private theorem cast_eval_coeff (p : ZP) (i : ℕ) : (val p (X:ZPoly)).coeff i=p.getD i 0 := by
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

private theorem axis_read {K : Type*} [Field K] (u : K) : zEval u regularNegAxis=val regularDeflatedR u := by
  show zEval u (val regularDeflatedR (X:ZPoly))=_
  have hx : zEval u (X:ZPoly)=u := eval₂_X _ _
  rw [Kronecker.map_horner,hx]

set_option exponentiation.threshold 640 in
set_option maxRecDepth 4096 in
theorem regular_neg_axis_leading : (regularNegAxis.leadingCoeff:ZMod 17)≠0 := by
  have h : regularNegAxis.natDegree≤284 :=
    (Kronecker.horner_degree (R:=ℤ) regularDeflatedR).trans (by decide)
  have c : regularNegAxis.coeff 284≠0 := by rw [regularNegAxis,cast_eval_coeff]; decide
  rw [←coeff_natDegree,natDegree_eq_of_le_of_coeff_ne_zero h c,regularNegAxis,cast_eval_coeff]
  decide

theorem regular_neg_modulus_root {R : Type*} [CommRing R] (u : R)
    (ch : ((17:ℤ):R)=0) (root : val regularDeflatedR u=0) : val regularNegModulus u=0 := by
  have h := SmallResidue.eval_coefficients 17 ch
    (IntegerPolyRootReplay.scale regularNegRootScale regularDeflatedR) u
  rwa [regular_neg_modulus_check,IntegerPolyRootReplay.eval_scale,root,mul_zero] at h

theorem regular_neg_carrier_root {R : Type*} [CommRing R] (u g : R)
    (ch : ((17:ℤ):R)=0) (root : val regularNegModulus u=0)
    (even : tensorRead u g evenColumns=0) : evaluate u g regularNegCarrier=0 := by
  have eq : clean 17 regularNegModulus 284 regularNegCarrier=
      clean 17 regularNegModulus 284 (BivariateResidue.scale regularNegLeadInverse evenColumns) :=
    beq_iff_eq.mp regular_neg_carrier_check
  have h := congrArg (evaluate u g) eq
  rwa [evaluate_clean 17 ch root,evaluate_clean 17 ch root,evaluate_scale,
    eval_tensor_eq u g evenColumns,even,mul_zero] at h

theorem regular_neg_residue_nonzero {R : Type*} [Field R] (u g : R)
    (h : RootCondition regularNegMods u g) : Kronecker.value u g graphredtrace≠0 := by
  have inv := regular_negative_residue_inverse u g h
  intro zero
  rw [zero,mul_zero] at inv
  exact zero_ne_one inv

private theorem even_degree : (tensorPolynomial evenColumns).natDegree≤5 :=
  (tensorPolynomial_degree evenColumns).trans (by decide)

/-- Only integer polynomials are reduced. A characteristic-zero
original coefficient is never mapped to a residue field. -/
theorem regular_negative_no_common_root {K : Type*} [Field K] [CharZero K] (g u : K)
    (r₀ : val regularDeflatedR u=0) (e₀ : tensorRead u g evenColumns=0) :
    Kronecker.value u g graphredtrace≠0 := by
  let L := AlgebraicClosure (ZMod 17)
  let E := tensorPolynomial evenColumns
  let N := circuitPolynomial graphredtrace
  have ch : ((17:ℤ):L)=0 := by
    have q := congrArg (algebraMap (ZMod 17) L) (by decide : ((17:ℤ):ZMod 17)=0)
    simpa only [map_intCast,map_zero] using q
  have lead : (Int.castRingHom L) regularNegAxis.leadingCoeff≠0 := by
    intro h
    apply regular_neg_axis_leading
    apply (algebraMap (ZMod 17) L).injective
    rw [map_intCast,map_zero]
    exact h
  have finite := residue_projection_coprime (k:=L) regularNegAxis E N
    5 N.natDegree even_degree le_rfl (by
      intro v hr
      rw [axis_read] at hr
      have root := regular_neg_modulus_root v ch hr
      refine ⟨?_,?_⟩
      · have hx : zEval v (X:ZPoly)=v := eval₂_X _ _
        change zEval v ((tensorPolynomial evenColumns).coeff 5)≠0
        rw [tensorPolynomial_coeff,Kronecker.map_horner,hx]
        exact regularNegFibre.leading_ne_zero 17 ch (evenColumns.getD 5 [])
          regular_neg_leading_check v root
      · intro y h
        change tEval v y (tensorPolynomial evenColumns)=0 at h
        rw [tensorPolynomial_read] at h
        change tEval v y (circuitPolynomial graphredtrace)≠0
        rw [pencil_circuit_read]
        exact regular_neg_residue_nonzero v y ⟨ch,root,regular_neg_carrier_root v y ch root h⟩)
  have e : tEval u g E=0 := (tensorPolynomial_read u g evenColumns).trans e₀
  have nz := projected_value_ne_zero (Int.castRingHom L) regularNegAxis lead E N
    5 N.natDegree even_degree le_rfl (Or.inl (by decide)) finite u g ((axis_read u).trans r₀) e
  change tEval u g (circuitPolynomial graphredtrace)≠0 at nz
  rwa [pencil_circuit_read] at nz

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
