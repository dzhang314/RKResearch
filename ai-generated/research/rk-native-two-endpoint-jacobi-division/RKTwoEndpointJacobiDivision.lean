module

public import RKTwoEndpointWeightJacobi
public import RKCert.NodalPrimitive

import Mathlib.Tactic.Ring

@[expose] public section

/-! # A shared root and four weighted moments force affine Jacobi divisibility -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The four paid unit moments force the degree-at-most-four
remainder to be a multiple of the adjacent Jacobi polynomial.
A genuine shared root then vanishes on this remainder, making
the original polynomial an affine multiple of the degree-five line. -/
theorem degree_six_two_endpoint_moments_affine_multiple {V : K[X]} (vd : V.natDegree≤6)
    (paid : ∀ k : Fin 4,twoEndpointMoment k.val V=0) {x : K}
    (v0 : V.eval x=0) (j0 : (twoEndpointJacobiFive K).eval x=0) :
    ∃ Q : K[X],Q.natDegree≤1 ∧ V=Q*twoEndpointJacobiFive K := by
  let J := twoEndpointJacobiFive K
  have jt : J.coeff 5=132 := two_endpoint_jacobi_five_top_coeff
  have jnz : J.coeff 5≠0 := by rw [jt]; norm_num
  have jd : J.natDegree=5 := le_antisymm two_endpoint_jacobi_five_natDegree_le (le_natDegree_of_ne_zero jnz)
  have jlc : J.leadingCoeff=132 := by rw [←coeff_natDegree,jd,jt]
  let a : K := (132:K)⁻¹
  let M := C a*J
  have mM : M.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [jlc]; norm_num [a])
  have mD : M.natDegree=5 := (natDegree_C_mul (inv_ne_zero (by norm_num))).trans jd
  have mn : M≠1 := by intro e; rw [e,natDegree_one] at mD; omega
  have mroot : M.eval x=0 := by rw [show M=C a*J from rfl,eval_mul,j0,mul_zero]
  have mm (k : Fin 5) : twoEndpointMoment k.val M=0 := by
    change twoEndpointMoment k.val (C a*twoEndpointJacobiFive K)=0
    rw [←smul_eq_C_mul,map_smul,two_endpoint_jacobi_five_moments,smul_zero]
  let Q := V /ₘ M
  let R := V %ₘ M
  have qd : Q.natDegree≤1 := by
    change (V /ₘ M).natDegree≤1
    rw [natDegree_divByMonic _ mM,mD]
    omega
  have rd : R.natDegree≤4 := by
    have e := natDegree_modByMonic_lt V mM mn
    change R.natDegree < M.natDegree at e
    rw [mD] at e
    omega
  have euclidean : R+M*Q=V := modByMonic_add_div V M
  have form : Q=C (Q.coeff 0)+C (Q.coeff 1)*X :=
    (eq_X_add_C_of_degree_le_one (degree_le_natDegree.trans (by exact_mod_cast qd))).trans (add_comm _ _)
  have qmul : M*Q=C (Q.coeff 0)*M+C (Q.coeff 1)*(X*M) := by
    conv_lhs => rw [form]
    ring
  have remain (k : Fin 4) : twoEndpointMoment k.val R=0 := by
    have z := paid k
    have i0 : twoEndpointMoment k.val M=0 :=
      mm ⟨k.val,by have := k.isLt; omega⟩
    have j0' : twoEndpointMoment (k.val+1) M=0 :=
      mm ⟨k.val+1,by have := k.isLt; omega⟩
    rw [←euclidean,map_add,qmul,←smul_eq_C_mul,←smul_eq_C_mul,map_add,map_smul,map_smul,
      two_endpoint_moment_mul_X,i0,j0',smul_zero,smul_zero,zero_add,add_zero] at z
    exact z
  obtain ⟨c,hR⟩ := four_two_endpoint_moments_jacobi_line rd remain
  have mr := congrArg (fun W : K[X]=>W.eval x) euclidean
  rw [eval_add,eval_mul,mroot,zero_mul,add_zero,v0,hR,eval_mul,eval_C] at mr
  have c0 : c=0 := (mul_eq_zero.mp mr).resolve_right (two_endpoint_jacobi_adjacent_no_common_root j0)
  rw [c0,map_zero,zero_mul] at hR
  rw [hR,zero_add] at euclidean
  refine ⟨C a*Q,(natDegree_C_mul_le _ _).trans qd,euclidean.symm.trans ?_⟩
  dsimp only [M]
  ring

#print axioms degree_six_two_endpoint_moments_affine_multiple

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
