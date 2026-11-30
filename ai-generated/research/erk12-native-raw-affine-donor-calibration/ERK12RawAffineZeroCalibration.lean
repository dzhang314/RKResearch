module
public import ERK12RawNewtonNoLoss
public import ERK12OriginalAffineZeroExit
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch Polynomial
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 6) (Fin 6) K} {b y h : Fin 6→K}

/-- Two distinct genuine clock reads identify a bounded-degree
affine residual with the identity polynomial. -/
theorem affine_eq_X_of_two_reads {P : K[X]} {a d : K}
    (degree : P.degree<(2:WithBot ℕ)) (distinct : a≠d)
    (one : P.eval a=a) (two : P.eval d=d) : P=X := by
  classical
  apply sub_eq_zero.mp
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ({a,d}:Finset K)
  · rw [Finset.card_pair distinct]
    apply (degree_sub_le P X).trans_lt
    rw [max_lt_iff]
    exact ⟨degree,by simp⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|member
    · rw [eval_sub,one,eval_X,sub_self]
    · rw [Finset.mem_singleton.mp member,eval_sub,two,eval_X,sub_self]

variable [CharZero K]

/-- The two physical late rows calibrate the zero affine-pivot
branch. This is still a finite linear slice, not a tableau.
The original strict-transpose propagation is a separate lemma. -/
theorem raw_zero_affine_two_donor_calibration
    (strict : ∀ i j,i≤j→A i j=0) (endY : y 5=0) (endH : h 5=0)
    (penH : h 4≠0) (nearH : h 3≠0) (diff : y 3≠y 4)
    (hzero : mat A.transpose h=0)
    (b1 : (2:K) • mat A.transpose (fun i=>y i*b i)=quadraticShadow b y h)
    (P D : K[X]) (degree : P.degree<(2:WithBot ℕ)) (penRead : P.eval (y 4)=y 4)
    (b2 : (3:K) • mat A.transpose (fun i=>y i^2*b i)=
      (fun i=>y i^3*b i+P.eval (y i)*h i))
    (yg : (4:K) • mat A.transpose (diag y (quadraticShadow b y h))=
      diag y (diag y (quadraticShadow b y h))+(fun i=>D.eval (y i)*h i)) :
    y 3≠0 ∧ P=X ∧ D.eval (y 3)=0 := by
  let G := quadraticShadow b y h
  have turn := congrFun hzero (3:Fin 6)
  rw [raw_transpose_3_of_zero_end strict h endH,Pi.zero_apply] at turn
  have edge := (mul_eq_zero.mp turn).resolve_right penH
  have b1Tail : (fun i=>y i*b i) (5:Fin 6)=0 := by simp [endY]
  have b2Tail : (fun i=>y i^2*b i) (5:Fin 6)=0 := by simp [endY]
  have g3 := congrFun b1 (3:Fin 6)
  change (2:K)*mat A.transpose (fun i=>y i*b i) 3=h 3+y 3^2*b 3 at g3
  rw [raw_transpose_3_of_zero_end strict _ b1Tail,edge,zero_mul,mul_zero] at g3
  have noZero : y 3≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0),zero_mul,add_zero] at g3
    exact nearH g3.symm
  have b2Read := congrFun b2 (3:Fin 6)
  change (3:K)*mat A.transpose (fun i=>y i^2*b i) 3=
    y 3^3*b 3+P.eval (y 3)*h 3 at b2Read
  rw [raw_transpose_3_of_zero_end strict _ b2Tail,edge,zero_mul,mul_zero] at b2Read
  have paid : (P.eval (y 3)-y 3)*h 3=0 := by linear_combination -b2Read+y 3*g3
  have p3 := sub_eq_zero.mp ((mul_eq_zero.mp paid).resolve_right nearH)
  have Pdef := affine_eq_X_of_two_reads degree diff p3 penRead
  refine ⟨noZero,Pdef,?_⟩
  have tail : diag y G 5=0 := by rw [diag_apply,endY,zero_mul]
  have atNear := congrFun yg (3:Fin 6)
  change (4:K)*mat A.transpose (diag y G) 3=y 3*(y 3*G 3)+D.eval (y 3)*h 3 at atNear
  rw [raw_transpose_3_of_zero_end strict _ tail,edge,zero_mul,mul_zero,show G 3=0 from g3.symm,
    mul_zero,mul_zero,zero_add] at atNear
  exact (mul_eq_zero.mp atNear.symm).resolve_right nearH

#print axioms affine_eq_X_of_two_reads
#print axioms raw_zero_affine_two_donor_calibration

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
