module

public import RKCert.ReviewedNative.SixAffineProducts

@[expose] public section

/-! A ten-point check of a polynomial identity of degree at most nine is
valid at every specialization of the parameter, including a common zero
of the two quintics if one existed. -/
namespace RKResearch.Certified.SixAffineProducts
open Polynomial
open scoped BigOperators Polynomial
variable {K : Type*} [Field K]

def powerAt {n : ℕ} (q : Fin n→K) (t : K) := ∑i,q i*t^i.val

private noncomputable def polyAt {n : ℕ} (q : Fin n→K) : K[X] := ∑i,C (q i)*X^i.val

private theorem scalar_eval {n : ℕ} (q : Fin n→K) (t : K) : (polyAt q).eval t=powerAt q t := by
  simp only [polyAt,powerAt,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

private theorem degree_step {n : ℕ} (q : Fin (n+1)→K) : (polyAt q).natDegree≤n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem quintics_coprime [CharZero K] (a b : Fin 5→K) (f h : Fin 6→K)
    (grid : ∀i : Fin 10,powerAt a (i.val:K)*powerAt f (i.val:K)+powerAt b (i.val:K)*powerAt h (i.val:K)=1)
    (t : K) (vf : powerRead f t=0) (vh : powerRead h t=0) : False := by
  let q:=polyAt a*polyAt f+polyAt b*polyAt h
  have forms (z : K) : q.eval z=powerAt a z*powerAt f z+powerAt b z*powerAt h z:=by
    simp only [q,eval_add,eval_mul,scalar_eval]
  have low : q.natDegree≤9 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add (degree_step a) (degree_step f)))
      (natDegree_mul_le.trans (Nat.add_le_add (degree_step b) (degree_step h)))
  have sep : Function.Injective (fun i : Fin 10=>(i.val:K)):=fun _ _ e=>Fin.ext (Nat.cast_injective e)
  have id:=eq_of_natDegree_lt_card_of_eval_eq q (1:K[X]) sep
    (fun i=>(forms _).trans ((grid i).trans (eval_one.symm)))
    (by simp only [Fintype.card_fin,natDegree_one];omega)
  have eq : q.eval t=1:=(congrArg (eval t) id).trans eval_one
  change powerAt f t=0 at vf
  change powerAt h t=0 at vh
  rw [forms,vf,vh,mul_zero,mul_zero,add_zero] at eq
  exact zero_ne_one eq

end RKResearch.Certified.SixAffineProducts
