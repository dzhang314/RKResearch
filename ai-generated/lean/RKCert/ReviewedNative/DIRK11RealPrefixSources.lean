module

public import RKCert.ReviewedNative.DIRK11RealRootSelections
public import RKCert.ReviewedNative.DIRK11RealJacobiPencil

@[expose] public section

/-! Actual named prefix polynomials, checked locally against the
finite arithmetic registers. -/
namespace RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix

open Polynomial
open scoped Polynomial

private theorem j4 (x : ℝ) : (Jacobi.J4 : ℝ[X]).eval x=1-14*x+56*x^2-84*x^3+42*x^4 := by
  simp [Jacobi.J4,Jacobi.coeff4,Fin.sum_univ_succ]
  ring

private theorem j5 (x : ℝ) :
    (Jacobi.J5 : ℝ[X]).eval x= -1+20*x-120*x^2+300*x^3-330*x^4+132*x^5 := by
  simp [Jacobi.J5,Jacobi.coeff5,Fin.sum_univ_succ]
  ring

theorem clock_leader (w : Inputs) : v62 w=132*w.z^5*(Jacobi.J4 : ℝ[X]).eval w.z := by
  rw [j4]
  simp only [v62,v61,v60,v54,v42,v0,v17,v15,v14,v12,v11,v9,v8,v6,v5,v7,v10,v13,v16,v18]
  norm_num
  ring

/-- Exact synthetic division by the fixed Jacobi root at T=z. -/
theorem clock_source (w : Inputs) (u : ℝ) (nz : v62 w≠0) :
    (Jacobi.pencil w.z).eval (w.z*u)=(u-1)*v62 w*(Q w).eval u := by
  have h0 : (Jacobi.pencil w.z).eval w.z=0 := by simp [Jacobi.pencil,mul_comm]
  calc
    _ = (Jacobi.pencil w.z).eval (w.z*u)-(Jacobi.pencil w.z).eval w.z := by rw [h0,sub_zero]
    _ = v41 w*(u-1)+v47 w*(u^2-1)+v53 w*(u^3-1)+v59 w*(u^4-1)+v62 w*(u^5-1) := by
      simp only [Jacobi.pencil,eval_sub,eval_mul,eval_C,j4,j5,
        v41,v40,v39,v38,v37,v47,v46,v45,v44,v43,v42,v53,v52,v51,v50,v49,v48,
        v59,v58,v57,v56,v55,v62,v61,v60,v54,v17,v15,v14,v12,v11,v9,v8,v6,v5,v7,v10,v13,
        v16,v33,v31,v30,v28,v27,v25,v24,v22,v21,v19,v18,v20,v23,v26,v29,v32,v0]
      norm_num
      ring
    _ = _ := by
      rw [Q,quartic_eval]
      simp only [v69,v70,v71,v72,v66,v65,v64,v63,v68,v16]
      norm_num
      field_simp [nz]
      ring

/-- The actual ordinary cubic quotient S=Q/(X-a). The lower
coefficients are the ones already used in the P and F registers. -/
noncomputable def ordinaryCoefficients (w : Inputs) : ℝ[X] :=
  Contact.cubic (v77 w) (v75 w) (v73 w) 1

theorem ordinary_factor_eval (w : Inputs) (ha : (Q w).eval w.a=0) (u : ℝ) :
    (Q w).eval u=(u-w.a)*(ordinaryCoefficients w).eval u := by
  calc
    _ = (u-w.a)*(ordinaryCoefficients w).eval u+(Q w).eval w.a := by
      simp only [Q,quartic_eval,ordinaryCoefficients,Contact.cubic_eval,v77,v76,v75,v74,v73,v1,v16]
      norm_num
      ring
    _ = _ := by rw [ha,add_zero]

/-- Exact conditional-cubic source equation. -/
theorem conditional_source (w : Inputs) (u : ℝ) :
    (P w).eval u =
      u^3+(v75 w-3*v73 w-v77 w)*u^2/2+(6*v75 w-9*v77 w)*u/2-9*v77 w := by
  simp only [P,quartic_eval,v81,v90,v97,v80,v82,v83,v84,v85,v86,v87,v89,v91,v92,v93,v94,v95,v96,
    v4,v16]
  norm_num
  ring

noncomputable def bEval (w : Inputs) (u : ℝ) := v117 w+v113 w*u
noncomputable def cEval (w : Inputs) (u : ℝ) := v139 w+v140 w*u+v141 w*u^2

/-- Actual first-ghost cubic in the calibrated linear/quadratic
source pair. This proves the equality at all real test points. -/
theorem first_source (w : Inputs) (u : ℝ) :
    (F w).eval u=cEval w u*(bEval w u+u-1)-(u-1)*(bEval w u)^2 := by
  simp only [F,quartic_eval,bEval,cEval,v164,v165,v166,v167,v163,v162,v161,v160,v159,v158,
    v157,v156,v155,v154,v153,v152,v151,v150,v149,v148,v147,v146,v145,v144,v143,v142,
    v4,v16,v32]
  norm_num
  ring

end RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix

#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.clock_source
#print axioms RKResearch.Certified.Graded.DualMoment11.RealInterval.IntegerTrace.RootPrefix.first_source
