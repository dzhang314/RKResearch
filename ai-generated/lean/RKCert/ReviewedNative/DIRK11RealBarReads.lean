module

public import RKCert.ReviewedNative.DIRK11RealRemainderIngress
public import RKCert.ReviewedNative.DIRK11JacobiQuadrature
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The emitted four inverse coefficients and all three cubic bar
outputs satisfy the actual real sample equations. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace
open Polynomial
open scoped Polynomial

private theorem shift1 (x : Contact.Inputs) (u : ℝ) :
    (polyIn1 x).eval u=u*(polyIn0 x).eval u := by
  simp only [polyIn1,polyIn0,eval_add,eval_mul,eval_C,eval_X,eval_pow,extra4]
  norm_num
  ring

private theorem shift2 (x : Contact.Inputs) (u : ℝ) :
    (polyIn2 x).eval u=u^2*(polyIn0 x).eval u := by
  simp only [polyIn2,polyIn0,eval_add,eval_mul,eval_C,eval_X,eval_pow,extra4]
  norm_num
  ring

private theorem shift3 (x : Contact.Inputs) (u : ℝ) :
    (polyIn3 x).eval u=u^3*(polyIn0 x).eval u := by
  simp only [polyIn3,polyIn0,eval_add,eval_mul,eval_C,eval_X,eval_pow,extra4]
  norm_num
  ring

/-- The literal four-sample solver produces an inverse of Pg
at every root of the same monic divisor. No sample fit is assumed. -/
theorem inverse_at_sample (x : Contact.Inputs) (guard : Contact.Sweep.Domain x)
    (u : ℝ) (sample : (modulus x).eval u=0) :
    (polyIn0 x).eval u*(inversePolynomial x).eval u=1 := by
  have h := actual_inverse x guard
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [stage0,stage5,Fin.sum_univ_succ,Contact.v15,extra4] at h0 h1 h2 h3
  calc
    _ = Contact.v256 x*(polyIn0 x).eval u+Contact.v259 x*(polyIn1 x).eval u+
        Contact.v262 x*(polyIn2 x).eval u+Contact.v253 x*(polyIn3 x).eval u := by
      rw [shift1,shift2,shift3]
      simp only [inversePolynomial,eval_add,eval_mul,eval_C,eval_X,eval_pow]
      ring
    _ = _ := by
      rw [sample0 sample,sample1 sample,sample2 sample,sample3 sample]
      simp only [polyOut0,polyOut1,polyOut2,polyOut3,eval_add,eval_mul,eval_C,eval_X,eval_pow]
      linear_combination h0+u*h1+u^2*h2+u^3*h3

/-- The three actual cubic quotients obey the required sample
identities for Hc, delta and the second V primitive, respectively. -/
theorem bar_reads (x : Contact.Inputs) (guard : Contact.Sweep.Domain x)
    (u : ℝ) (sample : (modulus x).eval u=0) :
    (polyIn0 x).eval u*(Contact.barH x).eval u=(hSource x).eval u ∧
    (polyIn0 x).eval u*(Contact.barDelta x).eval u=(deltaSource x).eval u ∧
    (polyIn0 x).eval u*(polyOut6 x).eval u=(momentSource x).eval u := by
  have h := inverse_at_sample x guard u sample
  have hbar : Contact.barH x=polyOut4 x := rfl
  have dbar : Contact.barDelta x=polyOut5 x := rfl
  have part (w : ℝ) :
      (polyIn0 x).eval u*(w*(inversePolynomial x).eval u)=w := by
    rw [show (polyIn0 x).eval u*(w*(inversePolynomial x).eval u)=
      w*((polyIn0 x).eval u*(inversePolynomial x).eval u) by ring,h,mul_one]
  constructor
  · rw [hbar,←sample4 sample,product4]
    exact part _
  constructor
  · rw [dbar,←sample5 sample,product5]
    exact part _
  · rw [←sample6 sample,product6]
    exact part _

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.inverse_at_sample
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.bar_reads
