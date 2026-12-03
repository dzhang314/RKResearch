module

public import RKCert.ReviewedNative.FiveProductClear
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
namespace RKResearch.Certified.FiveAffineQuintic
open Polynomial
open scoped BigOperators Polynomial
variable {K : Type*} [Field K]

def aff (a b : Fin 5→K) (z : K) (i : Fin 5) := a i+z*b i

def choose (hit rest : Fin 5→K) (i j : Fin 5) := if j=i then hit j else rest j

def terms (c : K) (w m0 m1 u0 u1 : Fin 5→K) (z : K) : K :=
  c*(∏ j,aff m0 m1 z j)+∑ i,w i*∏ j,aff (choose u0 m0 i) (choose u1 m1 i) z j

def powerRead (a : Fin 6→K) (z : K) : K := ∑ i,a i*z^i.val

theorem choose_product (u m : Fin 5→K) (i : Fin 5) :
    (∏ j,choose u m i j)=u i*(∏ j∈Finset.univ.erase i,m j) := by
  rw [←Finset.mul_prod_erase Finset.univ (choose u m i) (Finset.mem_univ i)]
  simp only [choose]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact ite_eq_right (Finset.mem_erase.mp hj).1

theorem terms_are_form (c : K) (x n m0 m1 u0 u1 : Fin 5→K) (z : K) (k : ℕ) :
    terms c (fun i=>36*x i^k*n i^2) m0 m1 u0 u1 z=
    FiveProductClear.form (aff m0 m1 z) (aff u0 u1 z) n x c k := by
  have chooseAff (i j : Fin 5) :
      aff (choose u0 m0 i) (choose u1 m1 i) z j=choose (aff u0 u1 z) (aff m0 m1 z) i j:=by
    by_cases h : j=i <;> simp [aff,choose,h]
  simp only [terms,FiveProductClear.form,chooseAff,choose_product,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private noncomputable def linearP (a b : K) : K[X] := C a+X*C b
private noncomputable def productP (a b : Fin 5→K) : K[X] := ∏ j,linearP (a j) (b j)

private theorem product_bound (a b : Fin 5→K) : (productP a b).natDegree≤5 := by
  have lin (j : Fin 5) : (linearP (a j) (b j)).natDegree≤1:=by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  exact (natDegree_prod_le _ _).trans ((Finset.sum_le_sum (fun j _=>lin j)).trans (by simp))

private theorem product_value (a b : Fin 5→K) (z : K) : (productP a b).eval z=∏ i,aff a b z i := by
  simp only [productP,linearP,aff,eval_prod,eval_add,eval_mul,eval_X,eval_C]

/-- Six fixed rational evaluations identify the whole sum of five-factor
affine products. This is a polynomial identity, including every possible
drop in leading degree and every root of a factor. -/
theorem six_samples [CharZero K] (c : K) (w m0 m1 u0 u1 : Fin 5→K) (f : Fin 6→K)
    (paid : ∀ i : Fin 6,terms c w m0 m1 u0 u1 (i.val:K)=powerRead f (i.val:K)) (z : K) :
    terms c w m0 m1 u0 u1 z=powerRead f z := by
  let p : K[X]:=C c*productP m0 m1+∑ i,C (w i)*productP (choose u0 m0 i) (choose u1 m1 i)
  let q : K[X]:=∑ i,C (f i)*X^i.val
  have ph (y : K) : p.eval y=terms c w m0 m1 u0 u1 y:=by
    simp only [p,terms,eval_add,eval_mul,eval_C,eval_finsetSum,product_value]
  have qh (y : K) : q.eval y=powerRead f y:=by
    simp only [q,powerRead,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  have p5 : p.natDegree≤5:=by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans (product_bound _ _)) ?_
    exact natDegree_sum_le_of_forall_le _ _ (fun i _=>(natDegree_C_mul_le _ _).trans (product_bound _ _))
  have q5 : q.natDegree≤5:=by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have inj : Function.Injective (fun i : Fin 6=>(i.val:K)):=fun _ _ h=>Fin.ext (Nat.cast_injective h)
  have eq:=eq_of_natDegree_lt_card_of_eval_eq p q inj (fun i=>(ph _).trans ((paid i).trans (qh _).symm))
    (by simp only [Fintype.card_fin];omega)
  exact (ph z).symm.trans ((congrArg (eval z) eq).trans (qh z))

end RKResearch.Certified.FiveAffineQuintic
