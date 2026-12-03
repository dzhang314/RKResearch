module

public import RKAffineMissingModelEigenline
public import RKAnchoredModelPrimitiveInverse
public import RKModelZeroReadEigenProfile

@[expose] public section

/-! # At least three supporting model nodes cannot lose one affine model read -/
namespace RKCert.Forward.ModelPrimitive

open Polynomial
open RKCert.Forward.AffineMissingModel
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The actual shifted inverse primitive cannot preserve the two
affine generators when there is a missing simple model site and
at least three distinct supporting model sites. This statement
is about fixed scalar models, not physical RK stages. -/
theorem actual_missing_affine_model_false (n1 : 1≤n)
    (c z : Fin (n+1)→K) (distinct : Function.Injective c) (nonzero : ∀ i,c i≠0)
    (D : K[X]) (Dmonic : D.Monic) (Ddeg : D.natDegree=n+1)
    (roots : ∀ i,D.eval (c i)=0) (a : K)
    (first : ∃ A B : K, ∀ i,
      differentiateModel c (fun j=>(c j-a)*z j) i=(A+B*c i)*z i)
    (second : ∃ A B : K, ∀ i,
      differentiateModel c (fun j=>(c j-a)*(c j*z j)) i=(A+B*c i)*z i)
    {o i j k : Fin (n+1)} (zo : z o=0) (simple : D.derivative.eval (c o)≠0)
    (zi : z i≠0) (zj : z j≠0) (zk : z k≠0)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : False := by
  let read := (Polynomial.lcoeff K n).comp (modelInterpolant c)
  let u : Fin (n+1)→K := fun i=>(c i)^2*D.derivative.eval (c i)
  have bru (v : Fin (n+1)→K) (i : Fin (n+1)) :
      differentiateModel c (fun j=>c j*v j) i-c i*differentiateModel c v i=
        v i-read v*u i :=
    differentiateModel_commutator c v distinct nonzero D Dmonic Ddeg roots i
  have uo : u o≠0 := mul_ne_zero (pow_ne_zero 2 (nonzero o)) simple
  obtain ⟨top,eigval,eNZ,eigen⟩ :=
    missing_affine_model_forces_eigenline c z u a (differentiateModel c) read
      (differentiateModel_injective c distinct nonzero) bru first second
      ⟨o,zo,uo⟩ zi zj zk (distinct.ne ij) (distinct.ne ik) (distinct.ne jk)
  have zn : z≠0 := by
    intro e
    exact zi (congrFun e i)
  obtain ⟨_,r,b,nz,monomial⟩ :=
    actual_zero_read_eigen_profile n1 c z distinct nonzero D Dmonic Ddeg roots a
      eigval eNZ zn top eigen
  exact (mul_ne_zero nz (pow_ne_zero (r+1) (nonzero o))) ((monomial o).symm.trans zo)

#print axioms actual_missing_affine_model_false

end RKCert.Forward.ModelPrimitive
end
