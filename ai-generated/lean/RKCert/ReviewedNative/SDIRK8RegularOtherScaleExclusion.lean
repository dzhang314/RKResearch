module

public import RKCert.ReviewedNative.SDIRK8RegularOtherScaleResidueGates
public import RKCert.ReviewedNative.SDIRK8RegularOtherScaleProjection
public import RKCert.ReviewedNative.SDIRK8RegularOtherScalePhysicalProfile
public import RKCert.ReviewedNative.NativePencilResidueBridge
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open RKResearch ShiftedWords Polynomial IntegerPolyRootReplay BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337
open scoped Polynomial

local notation "val" => IntegerPolyRootReplay.eval
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

noncomputable def oddScaleAxis : ZPoly := val oddScaleRootData (X:ZPoly)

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

private theorem axis_read {K : Type*} [Field K] (u : K) : zEval u oddScaleAxis=val oddScaleRootData u := by
  show zEval u (val oddScaleRootData (X:ZPoly))=_
  have hx : zEval u (X:ZPoly)=u := eval₂_X _ _
  rw [Kronecker.map_horner,hx]

theorem odd_scale_axis_leading : (oddScaleAxis.leadingCoeff:ZMod 17)≠0 := by
  have h : oddScaleAxis.natDegree≤38 :=
    (Kronecker.horner_degree (R:=ℤ) oddScaleRootData).trans (by decide)
  have c : oddScaleAxis.coeff 38≠0 := by rw [oddScaleAxis,cast_eval_coeff]; decide
  rw [←coeff_natDegree,natDegree_eq_of_le_of_coeff_ne_zero h c,oddScaleAxis,cast_eval_coeff]
  decide

theorem actual_odd_modulus_root {R : Type*} [CommRing R] (u : R)
    (ch : ((17:ℤ):R)=0) (root : val oddScaleRootData u=0) : val oddScaleModulus u=0 := by
  have h := SmallResidue.eval_coefficients 17 ch
    (IntegerPolyRootReplay.scale oddScaleRootScale oddScaleRootData) u
  rwa [odd_scale_modulus_check,IntegerPolyRootReplay.eval_scale,root,mul_zero] at h

theorem actual_odd_carrier_root {R : Type*} [CommRing R] (u g : R)
    (ch : ((17:ℤ):R)=0) (root : val oddScaleModulus u=0)
    (even : tensorRead u g evenColumns=0) : evaluate u g oddScaleCarrier=0 := by
  have eq : clean 17 oddScaleModulus 38 oddScaleCarrier=
      clean 17 oddScaleModulus 38 (BivariateResidue.scale oddScaleLeadInverse evenColumns) :=
    beq_iff_eq.mp odd_scale_carrier_check
  have h := congrArg (evaluate u g) eq
  rwa [evaluate_clean 17 ch root,evaluate_clean 17 ch root,evaluate_scale,
    eval_tensor_eq u g evenColumns,even,mul_zero] at h

theorem odd_residue_G_nonzero {R : Type*} [CommRing R] [Nontrivial R] (u g : R)
    (h : RootCondition oddScaleModuli u g) : tensorRead u g discriminantColumns≠0 := by
  have inv := read_packed_product h odd_scale_G_inverse_check
  rw [eval_tensor_eq u g discriminantColumns] at inv
  intro zero
  rw [zero,mul_zero] at inv
  exact zero_ne_one (by
    simpa only [evaluate,IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero] using inv)

private theorem even_degree : (tensorPolynomial evenColumns).natDegree≤5 :=
  (tensorPolynomial_degree evenColumns).trans (by decide)

/-- Only integer polynomials are reduced. A characteristic-zero
original coefficient is never mapped to a residue field. -/
theorem regular_other_no_common_root {K : Type*} [Field K] [CharZero K] (g u : K)
    (r₀ : val oddScaleRootData u=0) (e₀ : tensorRead u g evenColumns=0) :
    tensorRead u g discriminantColumns≠0 := by
  let L := AlgebraicClosure (ZMod 17)
  let E := tensorPolynomial evenColumns
  let G := tensorPolynomial discriminantColumns
  have ch : ((17:ℤ):L)=0 := by
    have q := congrArg (algebraMap (ZMod 17) L) (by decide : ((17:ℤ):ZMod 17)=0)
    simpa only [map_intCast,map_zero] using q
  have lead : (Int.castRingHom L) oddScaleAxis.leadingCoeff≠0 := by
    intro h
    apply odd_scale_axis_leading
    apply (algebraMap (ZMod 17) L).injective
    rw [map_intCast,map_zero]
    exact h
  have finite := residue_projection_coprime (k:=L) oddScaleAxis E G
    5 G.natDegree even_degree le_rfl (by
      intro v hr
      rw [axis_read] at hr
      have root := actual_odd_modulus_root v ch hr
      refine ⟨?_,?_⟩
      · have hx : zEval v (X:ZPoly)=v := eval₂_X _ _
        change zEval v ((tensorPolynomial evenColumns).coeff 5)≠0
        rw [tensorPolynomial_coeff,Kronecker.map_horner,hx]
        exact oddScaleFibre.leading_ne_zero 17 ch (evenColumns.getD 5 [])
          odd_scale_leading_check v root
      · intro y h
        change tEval v y (tensorPolynomial evenColumns)=0 at h
        rw [tensorPolynomial_read] at h
        change tEval v y (tensorPolynomial discriminantColumns)≠0
        rw [tensorPolynomial_read]
        exact odd_residue_G_nonzero v y ⟨ch,root,actual_odd_carrier_root v y ch root h⟩)
  have e : tEval u g E=0 := (tensorPolynomial_read u g evenColumns).trans e₀
  have nz := projected_value_ne_zero (Int.castRingHom L) oddScaleAxis lead E G
    5 G.natDegree even_degree le_rfl (Or.inl (by decide)) finite u g ((axis_read u).trans r₀) e
  change tEval u g (tensorPolynomial discriminantColumns)≠0 at nz
  rwa [tensorPolynomial_read] at nz

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- No off-carrier actual all-dirty scale unequal to both signs remains. -/
theorem actual_regular_other_scale_excluded (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g)
    (off : carrier g (F.t/g)≠0) (f : Fit F) (hp : f.lam≠1) (hm : f.lam≠-1) : False := by
  obtain ⟨e,k,v⟩ := actual_regular_other_profile F o lo ng hd dirty shared off f hp hm
  have w := actual_front_opening_guards F o lo ng hd dirty
  have r := regular_axis_zero g (F.t/g) e k w.u1 w.u2 w.chi
  exact regular_other_no_common_root g (F.t/g) r
    ((evenColumns_read g (F.t/g)).trans e) ((discriminantColumns_read g (F.t/g)).trans v)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
