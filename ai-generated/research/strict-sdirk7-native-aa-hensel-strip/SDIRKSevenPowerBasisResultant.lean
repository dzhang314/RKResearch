module
public import SDIRKSevenCompressedDeterminant
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace RKResearch.Certified.CoefficientResultant

open Module
open scoped Matrix BigOperators

variable {R A I J : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype I] [Fintype J]

omit [Fintype J] in
/-- Read a linear combination in a finite algebra through basis coordinates. -/
theorem repr_sum_prod (b : Basis J R A) (f : I→R) (a : I→A) (j : J) :
    b.repr (∑ i,algebraMap R A (f i)*a i) j=∑ i,f i*b.repr (a i) j := by
  simp only [←Algebra.smul_def,map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem powerBasis_mul_repr {r : Nat} (b : Basis (Fin r) R A) (z : A)
    (hbase : ∀ i,b i=z^i.val) (f x : A) (j : Fin r) :
    b.repr (f*x) j=∑ i,b.repr f i*b.repr (z^i.val*x) j := by
  have h := congrArg (fun a:A=>a*x) (b.sum_repr f)
  simp only [Algebra.smul_def,Finset.sum_mul,hbase,mul_assoc] at h
  rw [←h,repr_sum_prod]

/-- If the first nominal polynomial vanishes in any algebra with a power
basis of size r≤d, the fixed Sylvester determinant is forced to zero by
singularity of multiplication by the second residue. No assumptions on
coefficient degrees, splitting, or the coefficient ring being a field. -/
theorem fixedResultant_zero_of_powerBasis_norm {d e r : Nat} (a : Fin (d+1)→R) (b : Fin (e+1)→R)
    (hr : r≤d) (base : Basis (Fin r) R A) (z : A) (hb : ∀ i,base i=z^i.val)
    (fzero : evalCoeffs (fun i=>algebraMap R A (a i)) z=0)
    (norm : (Algebra.leftMulMatrix base (evalCoeffs (fun i=>algebraMap R A (b i)) z)).det=0) :
    fixedResultant a b=0 := by
  classical
  let N := d+e
  let M := fixedSylvester a b
  let h := evalCoeffs (fun i=>algebraMap R A (b i)) z
  let V : Matrix (Fin N) (Fin r) R := fun i j=>base.repr (z^i.val) j
  let H : Matrix (Fin r) (Fin r) R := fun i j=>base.repr (z^i.val*h) j
  have hH : H=(Algebra.leftMulMatrix base h).transpose := by
    ext i j
    rw [Matrix.transpose_apply,Algebra.leftMulMatrix_eq_repr_mul,hb]
    exact congrArg (fun u:A=>base.repr u j) (mul_comm _ _)
  have dh : H.det=0 := by rw [hH,Matrix.det_transpose]; exact norm
  have left (i : Fin d) (j : Fin r) : (M*V) (Fin.castAdd e i) j=base.repr (z^i.val*h) j := by
    have sum := shifted_eval (fun k=>algebraMap R A (b k)) z i.val (len:=N) (by
      dsimp [N]; have := i.isLt; omega)
    simp_rw [shiftedCoeff_map] at sum
    rw [Matrix.mul_apply]
    have row (k : Fin N) : M (Fin.castAdd e i) k=shiftedCoeff b i.val k.val := by
      simp only [M,fixedSylvester,Fin.addCases_left]
    simp only [row]
    change (∑ k : Fin N,shiftedCoeff b i.val k.val*base.repr (z^k.val) j)=_
    rw [←repr_sum_prod,sum]
  have right (i : Fin e) (j : Fin r) : (M*V) (Fin.natAdd d i) j=0 := by
    have sum := shifted_eval (fun k=>algebraMap R A (a k)) z i.val (len:=N) (by
      dsimp [N]; have := i.isLt; omega)
    simp_rw [shiftedCoeff_map] at sum
    rw [Matrix.mul_apply]
    have row (k : Fin N) : M (Fin.natAdd d i) k=shiftedCoeff a i.val k.val := by
      simp only [M,fixedSylvester,Fin.addCases_right]
    simp only [row]
    change (∑ k : Fin N,shiftedCoeff a i.val k.val*base.repr (z^k.val) j)=0
    rw [←repr_sum_prod,sum,fzero,mul_zero,map_zero,Finsupp.zero_apply]
  let p : Fin r ⊕ Fin (N-r) ≃ Fin N := finSumFinEquiv.trans (finCongr (by dsimp [N]; omega))
  have pleft (i : Fin r) : p (.inl i)=Fin.castAdd e ⟨i.val,by have := i.isLt; omega⟩ := by
    apply Fin.ext
    simp [p]
  let M' := M.submatrix p p
  let V' := V.submatrix p id
  let K : Matrix (Fin (N-r)) (Fin r) R := fun i j=>
    if (p (.inr i)).val<d then base.repr (z^(p (.inr i)).val) j else 0
  have product : M'*V'=(M*V).submatrix p id := Matrix.submatrix_mul_equiv M V p p id
  have vtop (i j : Fin r) : V' (.inl i) j=(1:Matrix (Fin r) (Fin r) R) i j := by
    change base.repr (z^(p (.inl i)).val) j=_
    rw [pleft]
    change base.repr (z^i.val) j=_
    rw [←hb, Basis.repr_self,Matrix.one_apply,Finsupp.single_apply]
  have htop (i j : Fin r) : (M'*V') (.inl i) j=H i j := by
    rw [product,Matrix.submatrix_apply,pleft]
    exact left _ _
  have hbottom (i : Fin (N-r)) (j : Fin r) : (M'*V') (.inr i) j=(K*H) i j := by
    rw [product,Matrix.submatrix_apply]
    let k := p (.inr i)
    change (M*V) k j=(K*H) i j
    have klt := k.isLt
    by_cases hk : k.val<d
    · have e : k=Fin.castAdd e ⟨k.val,hk⟩ := Fin.ext rfl
      change (M*V) k j=∑ u : Fin r,(if k.val<d then base.repr (z^k.val) u else 0)*H u j
      simp only [ite_eq_left hk]
      conv_lhs => rw [e,left]
      exact powerBasis_mul_repr base z hb _ h j
    · let l : Fin e := ⟨k.val-d,by dsimp [N] at klt; omega⟩
      have hkl : k=Fin.natAdd d l := Fin.ext (by change k.val=d+(k.val-d); omega)
      change (M*V) k j=∑ u : Fin r,(if k.val<d then base.repr (z^k.val) u else 0)*H u j
      simp only [ite_eq_right hk,zero_mul,Finset.sum_const_zero]
      rw [hkl,right]
  have res := det_zero_of_compressed_rows M' V' H K vtop htop hbottom dh
  change (M.submatrix p p).det=0 at res
  rw [Matrix.det_submatrix_equiv_self] at res
  exact res

#print axioms powerBasis_mul_repr
#print axioms fixedResultant_zero_of_powerBasis_norm

end RKResearch.Certified.CoefficientResultant
end
