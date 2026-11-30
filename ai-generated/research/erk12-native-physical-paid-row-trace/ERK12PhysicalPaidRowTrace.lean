module
public import ERK12PhysicalPaidSlice
public import RKCert.ReviewedNative.ERK11CausalTapFiltration

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s n : ℕ}

theorem paidStageWord_append
    (M D : (Fin s→K)→ₗ[K] (Fin s→K)) (l r : List Bool) :
    paidStageWord M D (l++r)=(paidStageWord M D l).comp (paidStageWord M D r) := by
  induction l with
  | nil => simp only [List.nil_append,paidStageWord,LinearMap.id_comp]
  | cons h tail ih =>
    cases h <;> simp only [List.cons_append,paidStageWord,ih,LinearMap.comp_assoc]

theorem paidStageWord_advances
    (M D : (Fin s→K)→ₗ[K] (Fin s→K)) (k : ℕ) :
    paidStageWord M D (List.replicate k true)=M^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,paidStageWord,ih,pow_succ']
    rfl

theorem paidStageWord_one_clock (M D : (Fin s→K)→ₗ[K] (Fin s→K)) (q j : ℕ) (v : Fin s→K) :
    paidStageWord M D (List.replicate q true ++ [false] ++ List.replicate j true) v=
      (M^q) (D ((M^j) v)) := by
  rw [paidStageWord_append,paidStageWord_append,paidStageWord_advances,paidStageWord_advances]
  rfl

theorem paidStageWord_tap {A : Matrix (Fin s) (Fin s) K} (D : (Fin s→K)→ₗ[K] (Fin s→K))
    (b v : Fin s→K) (q : ℕ) :
    row b (paidStageWord (mat A) D (List.replicate q true) v)=tap A b q v := by
  rw [paidStageWord_advances]
  rfl

variable {A : Matrix (Fin s) (Fin s) K} {b c h : Fin s→K}

theorem PhysicalPaidRetraction.preserves_b_row (Q : PhysicalPaidRetraction A b c h) (v : Fin s→K) :
    row b (Q.project v)=row b v := by
  rw [row_apply,row_apply,dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (Q.weight v) i

theorem PhysicalPaidRetraction.preserves_h_clockMoment (Q : PhysicalPaidRetraction A b c h)
    (v : Fin s→K) (k : ℕ) :
    clockMoment h c (Q.project v) k=clockMoment h c v k := by
  classical
  have same : allPoolSites h c (Q.project v)=allPoolSites h c v := by
    ext a
    rw [allPoolSites,allPoolSites,Finset.mem_filter,Finset.mem_filter,Q.pool v a]
  rw [allPoolMoment_grouped h c (Q.project v) k,allPoolMoment_grouped h c v k,same]
  exact Finset.sum_congr rfl (fun a _=>by rw [Q.pool v a])

theorem PhysicalPaidRetraction.preserves_h_row (Q : PhysicalPaidRetraction A b c h) (v : Fin s→K) :
    row h (Q.project v)=row h v := by
  have hm := Q.preserves_h_clockMoment v 0
  simpa only [clockMoment,pow_zero,one_mul] using hm

/-- The original row weights can be tested on each restricted
original word when that actual functional is preserved. No
statement about arbitrary rooted columns on the slice is made. -/
theorem PhysicalPaidRetraction.tail_paid_scalar
    (Q : PhysicalPaidRetraction A b c h) (ha : ∀ i j,i≤j→A i j=0)
    (cut : Fin s) (e : Fin n ↪o Fin s)
    (exactTail : sliceSlots e=retainedAtOrAfter Q.kept cut)
    (ell : Fin s→K) (keep : ∀ w,row ell (Q.project w)=row ell w)
    (word : List Bool) {v : Fin s→K} (support : ∀ i∉sliceSlots e,v i=0) :
    row (readPhysical e ell)
      (paidStageWord (mat (physicalSliceMatrix e Q.reduced)) (diag (readPhysical e c))
         word (readPhysical e v))=
      row ell (paidStageWord (mat A) (diag c) word v) := by
  have h := Q.tail_paid_word_read ha cut e exactTail word support
  rw [←h.2,readPhysical_row e ell h.1,keep]

#print axioms paidStageWord_one_clock
#print axioms PhysicalPaidRetraction.preserves_h_row
#print axioms PhysicalPaidRetraction.tail_paid_scalar

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
