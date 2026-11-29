module

public import RKCert.ReviewedNative.DIRK11RealBarReads
public import RKCert.ReviewedNative.DIRK11GhostMoments
public import RKCert.ReviewedNative.DIRK11RealPrefixSources

@[expose] public section

/-! The real sample programs act on the literal K3 source
polynomials, not just unrelated vectors with matching dimensions. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace
open Polynomial
open scoped Polynomial

noncomputable def S (x : Contact.Inputs) : ℝ[X] :=
  Contact.cubic (Contact.v65 x) (Contact.v63 x) (Contact.v61 x) 1

noncomputable def P (x : Contact.Inputs) : ℝ[X] :=
  X*(X^2+C x.p*X+C (x.p^2/(x.p+6)))

noncomputable def H (x : Contact.Inputs) : ℝ :=
  12*(x.p^2*(Contact.v61 x-x.p)-(x.p+6)*Contact.v65 x)

noncomputable def B (x : Contact.Inputs) : ℝ[X] :=
  C (Contact.v89 x)+C (Contact.v85 x)*X

noncomputable def kappa (x : Contact.Inputs) : ℝ := (x.p^3/H x)/(B x).eval 1

theorem ordinary_same (x : Contact.Inputs) : S x =
    RootPrefix.ordinaryCoefficients ⟨x.z,x.a,x.p,x.r,0,0⟩ := rfl

theorem modulus_at (x : Contact.Inputs) (u : ℝ) :
    (modulus x).eval u=(u-1)*(S x).eval u := by
  simp only [modulus,S,Contact.cubic_eval,eval_add,eval_mul,eval_C,eval_X,eval_pow,Contact.v144,
    Contact.v145,Contact.v146,Contact.v147,Contact.v148,Contact.v149,Contact.v31,Contact.v15]
  norm_num
  ring

theorem h_eq (x : Contact.Inputs) : Contact.v79 x=H x := by
  simp only [H,Contact.v79,Contact.v77,Contact.v76,Contact.v75,Contact.v74,Contact.v73,
    Contact.v72,Contact.v71,Contact.v70,Contact.v2,Contact.v66,Contact.v78]
  norm_num
  ring

theorem kappa_eq (x : Contact.Inputs) : Contact.v133 x=kappa x := by
  have num : Contact.v80 x=x.p^3 := by simp [Contact.v80,Contact.v70,Contact.v2]; ring
  have br : Contact.v131 x=(B x).eval 1 := by simp [B,Contact.v131,add_comm]
  simp only [Contact.v133,Contact.v132,Contact.v82,Contact.v81,num,h_eq,br,kappa,div_eq_mul_inv]

theorem pg_at (x : Contact.Inputs) (u : ℝ) :
    (polyIn0 x).eval u = (P x).eval u+kappa x*(S x).eval u := by
  simp only [polyIn0,P,S,Contact.cubic_eval,eval_add,eval_mul,eval_C,eval_X,eval_pow,
    Contact.v134,Contact.v135,Contact.v136,Contact.v137,Contact.v138,Contact.v139,
    Contact.v91,Contact.v90,Contact.v70,Contact.v74,Contact.v66,Contact.v2,Contact.v15,kappa_eq,
    div_eq_mul_inv]
  norm_num
  ring

private theorem hsource_at (x : Contact.Inputs) (u : ℝ) :
    (hSource x).eval u = u*(Jacobi.J4 : ℝ[X]).eval (x.z*u) := by
  simp [hSource,Jacobi.J4,Jacobi.coeff4,Fin.sum_univ_succ,extra4,
    Contact.v140,Contact.v141,Contact.v142,Contact.v143,
    Contact.v0,Contact.v4,Contact.v6,Contact.v9,Contact.v12,Contact.v15,
    Contact.v33,Contact.v39,Contact.v45]
  ring

private theorem prim_term (a : ℝ) (i : ℕ) (u : ℝ) :
    (Jacobi.primitive (C a*X^i)).eval u =
      (((i+1:ℕ):ℝ)⁻¹*a)*u^(i+1) := by
  rw [C_mul_X_pow_eq_monomial,Jacobi.primitive_monomial,eval_monomial]

noncomputable def R (x : Contact.Inputs) : ℝ[X] := X*S x

theorem delta_at (x : Contact.Inputs) (u : ℝ) :
    (deltaSource x).eval u= (Jacobi.primitive (R x)-Jacobi.primitive (X*R x)).eval u := by
  have h : R x=C (Contact.v65 x)*X^1+C (Contact.v63 x)*X^2+
        C (Contact.v61 x)*X^3+C 1*X^4 := by
    unfold R S Contact.cubic
    ring
  have g : X*R x=C (Contact.v65 x)*X^2+C (Contact.v63 x)*X^3+
        C (Contact.v61 x)*X^4+C 1*X^5 := by rw [h]; ring
  rw [g,h]
  simp only [eval_sub,map_add,eval_add,prim_term,deltaSource,eval_C,eval_mul,eval_X,eval_pow,
    extra4,Contact.v350,Contact.v362,Contact.v363,Contact.v364,Contact.v361,Contact.v352,
    Contact.v353,Contact.v354,Contact.v355,Contact.v356,Contact.v357,Contact.v358,Contact.v359,Contact.v360,
    Contact.v68,Contact.v351,Contact.v83,Contact.v31]
  norm_num
  ring

theorem moment_at (x : Contact.Inputs) (u : ℝ) :
    (momentSource x).eval u=(Jacobi.primitive (X^2*P x)).eval u := by
  have e : X^2*P x=C (x.p^2/(x.p+6))*X^3+C x.p*X^4+C 1*X^5 := by unfold P; simp only [C_1]; ring
  rw [e]
  simp only [momentSource,map_add,eval_add,prim_term,eval_C,eval_mul,eval_X,eval_pow,
    remReg620,remReg621,remReg478,extra4,Contact.v91,Contact.v90,Contact.v70,Contact.v74,
    Contact.v66,Contact.v2,Contact.v83,Contact.v354,div_eq_mul_inv]
  norm_num
  ring

theorem modulus_eq (x : Contact.Inputs) : modulus x=(X-1)*S x := by
  apply Polynomial.funext
  intro u
  rw [modulus_at]
  simp [eval_sub,eval_mul]

theorem pg_eq (x : Contact.Inputs) : polyIn0 x=P x+C (kappa x)*S x := by
  apply Polynomial.funext
  intro u
  rw [pg_at]
  simp

theorem delta_eq (x : Contact.Inputs) :
    deltaSource x=Jacobi.primitive (R x)-Jacobi.primitive (X*R x) :=
  Polynomial.funext (delta_at x)

theorem delta_derivative (x : Contact.Inputs) :
    derivative (deltaSource x)=(1-X)*R x := by
  rw [delta_eq,derivative_sub,Jacobi.derivative_primitive,Jacobi.derivative_primitive,sub_mul,one_mul]

/-- The same exact inverse proves the source mass denominator live
on every ordinary sample without a separate sign inference. -/
theorem pg_live (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (u : ℝ) (sample : (modulus x).eval u=0) :
    (P x).eval u+kappa x*(S x).eval u≠0 := by
  rw [←pg_at]
  intro z
  have h := inverse_at_sample x dom u sample
  rw [z,zero_mul] at h
  exact zero_ne_one h

/-- Exact ordinary sample coupling for the calibrated Gamma marker,
in the original reverse abscissa. This is the scalar mass-coupling
input before the common real-time rescaling U=zX. -/
theorem gamma_coupling (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (u : ℝ) (ou : u=1 ∨ (S x).eval u=0) :
    ((P x).eval u+kappa x*(S x).eval u)*(Contact.Gamma x).eval u =
      (Jacobi.primitive (R x)-Jacobi.primitive (X*R x)).eval u-
        Contact.epsilon x*(u*(Jacobi.J4 : ℝ[X]).eval (x.z*u)) := by
  have m : (modulus x).eval u=0 := by
    rw [modulus_at]
    rcases ou with h | h
    · rw [h,sub_self,zero_mul]
    · rw [h,mul_zero]
  obtain ⟨bH,bD,_⟩ := bar_reads x dom u m
  rw [←pg_at,Contact.gamma_eval,←delta_at,←hsource_at,mul_sub,←bD,←bH]
  ring

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.gamma_coupling

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.moment_at
