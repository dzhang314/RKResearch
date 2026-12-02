module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Embed a matrix and its independent affine entry as a literal last
coordinate. Both the vector and row actions are recorded. -/
namespace RKResearch.Certified.AffineLastMatrix
open scoped Matrix BigOperators
variable {m : Nat} {R : Type*} [CommRing R]

def extend (M : Matrix (Fin m) (Fin m) R) (z : R) (i j : Fin (m+1)) : R :=
  Fin.lastCases (Fin.lastCases z (fun _=>0) j) (fun a=>Fin.lastCases 0 (fun b=>M a b) j) i

@[simp] theorem ff (M : Matrix (Fin m) (Fin m) R) (z : R) (i j : Fin m) :
    extend M z i.castSucc j.castSucc=M i j := by simp [extend]
@[simp] theorem fl (M : Matrix (Fin m) (Fin m) R) (z : R) (i : Fin m) :
    extend M z i.castSucc (Fin.last m)=0 := by simp [extend]
@[simp] theorem lf (M : Matrix (Fin m) (Fin m) R) (z : R) (j : Fin m) :
    extend M z (Fin.last m) j.castSucc=0 := by simp [extend]
@[simp] theorem ll (M : Matrix (Fin m) (Fin m) R) (z : R) :
    extend M z (Fin.last m) (Fin.last m)=z := by simp [extend]

theorem mul_front (M : Matrix (Fin m) (Fin m) R) (z : R) (x : Fin (m+1)→R) (i : Fin m) :
    (extend M z *ᵥ x) i.castSucc=(M *ᵥ fun j=>x j.castSucc) i := by
  change (∑ j,extend M z i.castSucc j*x j)=_
  rw [Fin.sum_univ_castSucc]
  simp only [ff,fl,zero_mul,add_zero]
  rfl

theorem mul_last (M : Matrix (Fin m) (Fin m) R) (z : R) (x : Fin (m+1)→R) :
    (extend M z *ᵥ x) (Fin.last m)=z*x (Fin.last m) := by
  change (∑ j,extend M z (Fin.last m) j*x j)=_
  rw [Fin.sum_univ_castSucc]
  simp

theorem row_front (M : Matrix (Fin m) (Fin m) R) (z : R) (x : Fin (m+1)→R) (j : Fin m) :
    (x ᵥ* extend M z) j.castSucc=(fun i=>x i.castSucc) ⬝ᵥ (fun i=>M i j) := by
  change (∑ i,x i*extend M z i j.castSucc)=_
  rw [Fin.sum_univ_castSucc]
  simp only [ff,lf,mul_zero,add_zero]
  rfl

theorem row_last (M : Matrix (Fin m) (Fin m) R) (z : R) (x : Fin (m+1)→R) :
    (x ᵥ* extend M z) (Fin.last m)=x (Fin.last m)*z := by
  change (∑ i,x i*extend M z i (Fin.last m))=_
  rw [Fin.sum_univ_castSucc]
  simp

end RKResearch.Certified.AffineLastMatrix
