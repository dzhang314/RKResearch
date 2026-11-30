module
public import SDIRKSevenCoefficientResultant
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.CoefficientResultant

open scoped Matrix BigOperators
variable {R : Type*} [CommRing R]

/-- Nominal reciprocal read, including the prescribed zero coefficients. -/
def reciprocalEval {n : Nat} (a : Fin (n+1)→R) (x : R) : R :=
  ∑ i : Fin (n+1), a i*x^(n-i.val)

/-- The weighted read of a shifted row in the reciprocal monomial vector.
Neither a leading coefficient nor the reciprocal point must be a unit. -/
theorem shifted_reciprocal_eval {n len : Nat} (a : Fin (n+1)→R) (x : R) (s : Nat) (hs : s+n<len) :
    (∑ j : Fin len,shiftedCoeff a s j.val*x^(len-1-j.val)) =
      x^(len-1-(s+n))*reciprocalEval a x := by
  classical
  let emb : Fin (n+1) ↪ Fin len :=
    ⟨fun i=>⟨s+i.val,by have := i.isLt; omega⟩,fun i j h=>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let r : Fin len→R := fun j=>shiftedCoeff a s j.val*x^(len-1-j.val)
  have notin (j : Fin len) (h : j∉Finset.univ.map emb) : r j=0 := by
    have k : ¬ (s≤j.val ∧ j.val≤s+n) := by
      rintro ⟨a,b⟩
      let i : Fin (n+1) := ⟨j.val-s,by omega⟩
      have eq : emb i=j := Fin.ext (by change s+(j.val-s)=j.val; omega)
      exact h (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
    change shiftedCoeff a s j.val*x^(len-1-j.val)=0
    rw [shiftedCoeff,dite_eq_right k,zero_mul]
  have trim : (∑ j∈Finset.univ.map emb,r j)=(∑ j : Fin len,r j) :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ h=>notin j h)
  change (∑ j : Fin len,r j)=_
  rw [←trim,Finset.sum_map,reciprocalEval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have m : s≤s+i.val ∧ s+i.val≤s+n := by have := i.isLt; omega
  have point : shiftedCoeff a s (s+i.val)=a i := by
    rw [shiftedCoeff,dite_eq_left m]
    congr 1
    exact Fin.ext (by simp)
  have exp : len-1-(s+i.val)=(len-1-(s+n))+(n-i.val) := by have := i.isLt; omega
  change shiftedCoeff a s (s+i.val)*x^(len-1-(s+i.val))=_
  rw [point,exp,pow_add]
  ring

/-- A simultaneous projective root with reciprocal coordinate x in any
commutative ring kills the original fixed determinant. The last coordinate
of the kernel vector is one, even if x is nilpotent or zero. -/
theorem fixedResultant_eq_zero_of_common_reciprocal {d e : Nat}
    (a : Fin (d+1)→R) (b : Fin (e+1)→R) (hn : 0<d+e) (x : R)
    (ha : reciprocalEval a x=0) (hb : reciprocalEval b x=0) : fixedResultant a b=0 := by
  let M := fixedSylvester a b
  let y : Fin (d+e)→R := fun i=>x^(d+e-1-i.val)
  have ker : M *ᵥ y=0 := by
    funext i
    change ((fixedSylvester a b)*ᵥ (fun j : Fin (d+e)=>x^(d+e-1-j.val))) i=0
    induction i using Fin.addCases with
    | left i =>
      simp only [Matrix.mulVec,dotProduct,fixedSylvester,Fin.addCases_left]
      rw [shifted_reciprocal_eval b x i.val (by have := i.isLt; omega),hb,mul_zero]
    | right i =>
      simp only [Matrix.mulVec,dotProduct,fixedSylvester,Fin.addCases_right]
      rw [shifted_reciprocal_eval a x i.val (by have := i.isLt; omega),ha,mul_zero]
  exact det_zero_of_kernel_coordinate_one M y ⟨d+e-1,by omega⟩ (by simp [y]) ker

#print axioms fixedResultant_eq_zero_of_common_reciprocal

end RKResearch.Certified.CoefficientResultant
end
