module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-! Seven rational points determine any finite linear combination of products
of six affine forms. This is a coefficient identity after specialization,
including at zero factors and even when the degree drops below six. -/
namespace RKResearch.Certified.SixAffineProducts
open Polynomial
open scoped BigOperators Polynomial
variable {I K : Type*} [Fintype I] [Field K]

def read (w : I→K) (u d : I→Fin 6→K) (t : K) := ∑i,w i*(∏j,(u i j+t*d i j))
def powerRead (q : Fin 6→K) (t : K) := ∑i,q i*t^i.val

private noncomputable def aff (u d : K) : K[X] := C u+X*C d

private theorem aff_degree (u d : K) : (aff u d).natDegree≤1:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem seven_samples [CharZero K] (w : I→K) (u d : I→Fin 6→K) (q : Fin 6→K)
    (paid : ∀ i : Fin 7,read w u d (i.val:K)=powerRead q (i.val:K)) (t : K) :
    read w u d t=powerRead q t := by
  let p : K[X]:=∑i,C (w i)*(∏j,aff (u i j) (d i j))
  let b : K[X]:=∑i,C (q i)*X^i.val
  have ph (z : K) : p.eval z=read w u d z:=by
    simp only [p,read,aff,eval_finsetSum,eval_prod,eval_mul,eval_add,eval_C,eval_X]
  have qh (z : K) : b.eval z=powerRead q z:=by
    simp only [b,powerRead,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  have pd : p.natDegree≤6:=by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_sum (fun j _=>aff_degree _ _)).trans (by simp))
  have qd : b.natDegree≤5:=by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have inj : Function.Injective (fun i : Fin 7=>(i.val:K)):=fun _ _ h=>Fin.ext (Nat.cast_injective h)
  have eq:=eq_of_natDegree_lt_card_of_eval_eq p b inj (fun i=>(ph _).trans ((paid i).trans (qh _).symm))
    (by simp only [Fintype.card_fin];omega)
  exact (ph t).symm.trans ((congrArg (eval t) eq).trans (qh t))

end RKResearch.Certified.SixAffineProducts
