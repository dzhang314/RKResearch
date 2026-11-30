module

public import RKCert.ReviewedNative.DIRK13HermiteLow
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace RKResearch.Certified.Graded.DIRK13Hermite.LiteralFold

open RKResearch FiniteRootedTree Polynomial
open scoped Polynomial Matrix BigOperators FiniteRootedTree
open DualMoment11.Jacobi (primitive derivative_sub_const)

noncomputable section

section Transpose
variable {ι : Type*} [Fintype ι]

/-- Physical weighted transpose in reverse chronological indexing. The
scale multiplies all taps; the physical weights may have either sign. -/
def weightedTranspose (s : ℝ) (w : ι→ℝ) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j=>s*w j*T j i/(w i)

theorem weightedTranspose_read (s : ℝ) (w : ι→ℝ) (W : ∀ i,w i≠0)
    (T : Matrix ι ι ℝ) (f : ι→ℝ) :
    mat (weightedTranspose s w T).transpose (w*f)=s • (w*mat T f) := by
  ext i
  change (∑ j, (s*w i*T i j/w j)*(w j*f j))=s*(w i*(∑ j,T i j*f j))
  calc
    _=(∑ j, (s*w i)*(T i j*f j)) := by
      apply Finset.sum_congr rfl
      intro j _
      field_simp [W j]
    _=_ := by rw [←Finset.mul_sum]; ring

theorem transPair (N : Matrix ι ι ℝ) (p u : ι→ℝ) :
    row p (mat N u)=row (mat N.transpose p) u := by
  rw [row_apply,row_apply,mat_apply,mat_apply,←Matrix.dotProduct_transpose_mulVec N u p,
    dotProduct_comm]

variable [DecidableEq ι]

/-- Change exactly the last column in reverse indexing (the earliest
new forward stage). The restoration right-hand side is a full vector. -/
def restore (N : Matrix ι ι ℝ) (u F : ι→ℝ) (last : ι) : Matrix ι ι ℝ :=
  fun i j=>N i j+(if j=last then (F i-mat N u i)/(u last) else 0)

theorem restore_value (N : Matrix ι ι ℝ) (u F : ι→ℝ) (last : ι)
    (nz : u last≠0) : mat (restore N u F last) u=F := by
  ext i
  change (∑ j,(N i j+(if j=last then (F i-mat N u i)/(u last) else 0))*u j)=F i
  have extra : (∑ j,(if j=last then (F i-mat N u i)/u last else 0)*u j)=F i-mat N u i := by
    rw [Finset.sum_eq_single last]
    · simp [div_mul_cancel₀ _ nz]
    · intro j _ jl
      simp [jl]
    · simp
  rw [Finset.sum_congr rfl (fun j _=>
    add_mul (N i j) (if j=last then (F i-mat N u i)/u last else 0) (u j)),
    Finset.sum_add_distrib,extra]
  change mat N u i+(F i-mat N u i)=F i
  ring

theorem restore_transpose_read (N : Matrix ι ι ℝ) (u F p : ι→ℝ) (last : ι)
    (same : row p F=row p (mat N u)) :
    mat (restore N u F last).transpose p=mat N.transpose p := by
  ext j
  change (∑ i,(N i j+(if j=last then (F i-mat N u i)/u last else 0))*p i)=
    ∑ i,N i j*p i
  by_cases hj : j=last
  · simp only [ite_eq_left hj,add_mul,Finset.sum_add_distrib]
    have eq : (∑ i, (F i-mat N u i)/u last*p i)= (row p F-row p (mat N u))/u last := by
      simp only [row_apply,dotProduct,←Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [eq,same,sub_self,zero_div,add_zero]
  · simp [hj]

end Transpose

section Triangle

theorem weighted_reverse_zero {n : Nat} (s : ℝ) (w : Fin n→ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (tri : T.IsLowerTriangular)
    (i j : Fin n) (h : j < i) : weightedTranspose s w T i j=0 := by
  simp [weightedTranspose,tri h]

theorem restored_reverse_zero {n : Nat}
    (N : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (u F : Fin (n+1)→ℝ)
    (tri : ∀ i j,j < i → N i j=0) (i j : Fin (n+1)) (h : j < i) :
    restore N u F (Fin.last n) i j=0 := by
  have e : j ≠ Fin.last n := by
    intro e
    subst j
    have := i.isLt
    change n < i.val at h
    omega
  simp [restore,tri i j h,e]

end Triangle

section Hermite

variable {α β : Type*} [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]

def foldLinear (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) :
    (Sum α β→ℝ)→ₗ[ℝ] (Sum α β→ℝ) :=
  let l := (mat Aold).comp old
  let evDec := (ev c).comp (dec.comp old)
  let r := (ev c).comp (primitive.comp (dec.comp old))+(mat N).comp (new-evDec)
  { toFun := fun v=>Sum.elim (l v) (r v)
    map_add' := fun u v=>by ext i; cases i <;> simp
    map_smul' := fun h v=>by ext i; cases i <;> simp }

def foldMatrix (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) : Matrix (Sum α β) (Sum α β) ℝ :=
  (foldLinear Aold N dec c).toMatrix'

theorem fold_old (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) (v : Sum α β→ℝ) :
    old (mat (foldMatrix Aold N dec c) v)=mat Aold (old v) := by
  rw [mat_apply,foldMatrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem fold_new (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) (v : Sum α β→ℝ) :
    new (mat (foldMatrix Aold N dec c) v) =
      ev c (primitive (dec (old v)))+mat N (new v-ev c (dec (old v))) := by
  rw [mat_apply,foldMatrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem fold_clock_old (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) :
    cold (foldMatrix Aold N dec c)=nodes Aold :=
  fold_old Aold N dec c 1

theorem fold_clock_new (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) (d1 : dec 1=1) :
    cnew (foldMatrix Aold N dec c)=c := by
  change new (mat (foldMatrix Aold N dec c) 1)=c
  rw [fold_new]
  have oneE : ev c (1:ℝ[X])=1 := by ext i; simp
  have Jone : primitive (1:ℝ[X])=X := by simpa using Jpow 0
  change ev c (primitive (dec 1))+mat N (1-ev c (dec 1))=c
  rw [d1,oneE,Jone,sub_self,map_zero,add_zero]
  ext i
  simp

theorem left_right_zero (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) (i : α) (j : β) :
    foldMatrix Aold N dec c (.inl i) (.inr j)=0 := by
  have w : old (Pi.single (Sum.inr j : Sum α β) (1:ℝ))=(0 : α→ℝ) := by
    ext k
    simp [Pi.single_apply]
  rw [foldMatrix,LinearMap.toMatrix'_apply]
  change mat Aold (old (Pi.single (Sum.inr j : Sum α β) 1)) i=0
  rw [w,map_zero]
  rfl

theorem left_left_entry (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) (i j : α) :
    foldMatrix Aold N dec c (.inl i) (.inl j)=Aold i j := by
  have w : old (Pi.single (Sum.inl j : Sum α β) (1:ℝ))=Pi.single j 1 := by
    ext k
    simp [Pi.single_apply]
  rw [foldMatrix,LinearMap.toMatrix'_apply]
  change mat Aold (old (Pi.single (Sum.inl j : Sum α β) 1)) i=Aold i j
  rw [w,mat_apply,Matrix.mulVec_single_one,Matrix.col_apply]

theorem right_right_entry (Aold : Matrix α α ℝ) (N : Matrix β β ℝ)
    (dec : (α→ℝ)→ₗ[ℝ] ℝ[X]) (c : β→ℝ) (i j : β) :
    foldMatrix Aold N dec c (.inr i) (.inr j)=N i j := by
  have w : old (Pi.single (Sum.inr j : Sum α β) (1:ℝ))=(0 : α→ℝ) := by
    ext k
    simp [Pi.single_apply]
  have z : new (Pi.single (Sum.inr j : Sum α β) (1:ℝ))=Pi.single j 1 := by
    ext k
    simp [Pi.single_apply]
  rw [foldMatrix,LinearMap.toMatrix'_apply]
  change (ev c (primitive (dec (old (Pi.single (Sum.inr j : Sum α β) 1))))+
    mat N (new (Pi.single (Sum.inr j : Sum α β) 1)-ev c (dec (old (Pi.single (Sum.inr j : Sum α β) 1))))) i=N i j
  rw [w,z,map_zero,map_zero,map_zero,sub_zero,zero_add,mat_apply,Matrix.mulVec_single_one,
    Matrix.col_apply]

end Hermite

#print axioms weightedTranspose_read
#print axioms restore_value
#print axioms restore_transpose_read
#print axioms fold_clock_new

end
end RKResearch.Certified.Graded.DIRK13Hermite.LiteralFold
