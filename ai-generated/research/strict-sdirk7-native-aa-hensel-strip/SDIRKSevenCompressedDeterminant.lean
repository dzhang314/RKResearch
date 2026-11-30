module
public import SDIRKSevenCoefficientResultant
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.CoefficientResultant

open scoped Matrix BigOperators

variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Complete a rectangular test whose top square is the identity.
A small singular row block that spans all projected rows forces the full
determinant zero, including over rings with nilpotents. -/
theorem det_zero_of_compressed_rows (M : Matrix (I⊕J) (I⊕J) R) (V : Matrix (I⊕J) I R)
    (H : Matrix I I R) (K : Matrix J I R)
    (vtop : ∀ i j,V (.inl i) j=(1:Matrix I I R) i j)
    (ht : ∀ i j,(M*V) (.inl i) j=H i j)
    (hb : ∀ i j,(M*V) (.inr i) j=(K*H) i j) (hh : H.det=0) : M.det=0 := by
  let T : Matrix (I⊕J) (I⊕J) R := Matrix.fromBlocks 1 0 (V.submatrix Sum.inr id) 1
  have tt : T.det=1 := by simp [T]
  have tv : T.submatrix id Sum.inl=V := by
    ext (i|i) j
    · exact (vtop i j).symm
    · rfl
  have prod : (M*T).submatrix id Sum.inl=M*V := by
    rw [Matrix.submatrix_mul M T id id Sum.inl Function.bijective_id,tv]
    rfl
  have p (i : I⊕J) (j : I) : (M*T) i (.inl j)=(M*V) i j :=
    congrArg (fun A : Matrix (I⊕J) I R=>A i j) prod
  let B := (M*T).toBlocks₁₂
  let D := (M*T).toBlocks₂₂
  have form : M*T=Matrix.fromBlocks H B (K*H) D := by
    ext (i|i) (j|j)
    · exact (p _ _).trans (ht i j)
    · rfl
    · exact (p _ _).trans (hb i j)
    · rfl
  have fac : Matrix.fromBlocks H B (K*H) D=
      (Matrix.fromBlocks (1:Matrix I I R) 0 K (1:Matrix J J R)) *
        Matrix.fromBlocks H B 0 (D-K*B) := by
    rw [Matrix.fromBlocks_multiply]
    have e : K*B+(D-K*B)=D := by abel
    simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero,e]
  have z : (M*T).det=0 := by
    rw [form,fac,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,hh,zero_mul,mul_zero]
  rwa [Matrix.det_mul,tt,mul_one] at z

#print axioms det_zero_of_compressed_rows

end RKResearch.Certified.CoefficientResultant
end
