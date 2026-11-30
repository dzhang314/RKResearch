module
public import ERK12PhysicalPaidExtension
public import ERK12PhysicalPaidRowTrace
public import RKCert.ReviewedNative.RowAnnihilator

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch Reverse ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s n : ℕ}

abbrev clockWeightedRow (b c : Fin s→K) (f : K→K) : Fin s→K :=
  fun i=>f (c i)*b i

theorem clockWeightedRow_grouped (h c v : Fin s→K) (f : K→K) :
    row (clockWeightedRow h c f) v=
      ∑ z∈Finset.univ.image c,clockCharge h c v z*f z := by
  classical
  let S : Finset K := Finset.univ.image c
  simp only [clockWeightedRow,clockCharge,row_apply,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (c i)]
  · simp [clockPart]; ring
  · intro z hz different
    simp [clockPart,Ne.symm different]
  · intro no
    exact (no (Finset.mem_image_of_mem c (Finset.mem_univ i))).elim

variable {A : Matrix (Fin s) (Fin s) K} {b c h : Fin s→K}

theorem PhysicalPaidRetraction.preserves_b_weighted_row (Q : PhysicalPaidRetraction A b c h)
    (f : K→K) (v : Fin s→K) :
    row (clockWeightedRow b c f) (Q.project v)=row (clockWeightedRow b c f) v := by
  simp only [row_apply,dotProduct,clockWeightedRow,mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact congrFun (Q.weight v) i

theorem PhysicalPaidRetraction.preserves_h_weighted_row (Q : PhysicalPaidRetraction A b c h)
    (f : K→K) (v : Fin s→K) :
    row (clockWeightedRow h c f) (Q.project v)=row (clockWeightedRow h c f) v := by
  rw [clockWeightedRow_grouped,clockWeightedRow_grouped]
  apply Finset.sum_congr rfl
  intro a _
  rw [Q.pool v a]

/-- Exact row preserve/transfer on the realized retained final
submatrix. This is a linear dual identity and does not assume
any order for the transpose or the shortened tableau. -/
theorem PhysicalPaidRetraction.tail_adjoint_identity
    (Q : PhysicalPaidRetraction A b c h) (ha : ∀ i j,i≤j→A i j=0)
    (cut : Fin s) (e : Fin n ↪o Fin s)
    (exactTail : sliceSlots e=retainedAtOrAfter Q.kept cut)
    (u w : Fin s→K)
    (uKeep : ∀ v,row u (Q.project v)=row u v)
    (wKeep : ∀ v,row w (Q.project v)=row w v)
    (literal : mat A.transpose u=w) :
    mat (physicalSliceMatrix e Q.reduced).transpose (readPhysical e u)=readPhysical e w := by
  ext i
  let small := coordinate (K:=K) i
  let v := extendPhysical e small
  have support : ∀ j∉sliceSlots e,v j=0 := fun _=>extendPhysical_off e small
  have pl : readPhysical e v=small := by
    ext j
    exact extendPhysical_at e small j
  have ua := Q.tail_paid_scalar ha cut e exactTail u uKeep [true] support
  have wb := Q.tail_paid_scalar ha cut e exactTail w wKeep [] support
  change row (readPhysical e u) (mat (physicalSliceMatrix e Q.reduced) (readPhysical e v))=
    row u (mat A v) at ua
  change row (readPhysical e w) (readPhysical e v)=row w v at wb
  rw [pl,←row_mat_transpose,←row_mat_transpose,literal] at ua
  rw [←wb,pl,row_coordinate,row_coordinate] at ua
  exact ua

#print axioms clockWeightedRow_grouped
#print axioms PhysicalPaidRetraction.preserves_h_weighted_row
#print axioms PhysicalPaidRetraction.tail_adjoint_identity

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
