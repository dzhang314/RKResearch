module
public import ERK12RetainedSuffixGeometry
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s n : ℕ}

abbrev readPhysical (e : Fin n ↪o Fin s) (v : Fin s→K) : Fin n→K := fun i=>v (e i)

def sliceSlots (e : Fin n ↪o Fin s) : Finset (Fin s) := Finset.univ.image e

theorem mem_sliceSlots {e : Fin n ↪o Fin s} {i : Fin s} :
    i∈sliceSlots e ↔ ∃ j,e j=i := by simp [sliceSlots]

def physicalSliceMatrix (e : Fin n ↪o Fin s)
    (M : (Fin s→K)→ₗ[K] (Fin s→K)) : Matrix (Fin n) (Fin n) K :=
  (LinearMap.toMatrix' M).submatrix e e

theorem physicalSliceMatrix_strict (e : Fin n ↪o Fin s)
    {M : (Fin s→K)→ₗ[K] (Fin s→K)} (causal : Causal (Equiv.refl _) M) :
    ∀ i j,i≤j → physicalSliceMatrix e M i j=0 := by
  intro i j ij
  change LinearMap.toMatrix' M (e i) (e j)=0
  rw [LinearMap.toMatrix'_apply]
  apply causal (e i)
  intro k ki
  have diff : k≠e j := by
    intro eq
    have ord : e i≤e j := e.monotone ij
    exact (not_le_of_gt ki) (eq.symm ▸ ord)
  simp [diff]

private theorem supported_sum_read (e : Fin n ↪o Fin s) (f : Fin s→K)
    (support : ∀ i∉sliceSlots e,f i=0) :
    (∑ i : Fin n,f (e i))=∑ i : Fin s,f i := by
  have h : (∑ i∈sliceSlots e,f i)=∑ i : Fin n,f (e i) := by
    exact Finset.sum_image (fun i _ j _ same=>e.injective same)
  rw [←h]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ absent=>support i absent)

/-- Literal submatrix advance on a genuinely supported original vector.
All omitted summands are zero on that vector. -/
theorem readPhysical_mat (e : Fin n ↪o Fin s) (M : (Fin s→K)→ₗ[K] (Fin s→K))
    {v : Fin s→K} (support : ∀ i∉sliceSlots e,v i=0) :
    mat (physicalSliceMatrix e M) (readPhysical e v)=readPhysical e (M v) := by
  ext i
  let f : Fin s→K := fun j=>LinearMap.toMatrix' M (e i) j*v j
  change (∑ j : Fin n,f (e j))=M v (e i)
  rw [supported_sum_read e f (fun j absent=>by simp [f,support j absent])]
  have equ := congrFun (LinearMap.toMatrix'_mulVec M v) (e i)
  exact equ

theorem readPhysical_row (e : Fin n ↪o Fin s) (b : Fin s→K)
    {v : Fin s→K} (support : ∀ i∉sliceSlots e,v i=0) :
    row (readPhysical e b) (readPhysical e v)=row b v := by
  change (∑ i : Fin n,b (e i)*v (e i))=(∑ i : Fin s,b i*v i)
  exact supported_sum_read e (fun i=>b i*v i) (fun i absent=>by rw [support i absent,mul_zero])

/-- A strict current advance preserves support on every final segment
of its retained coordinate set. -/
theorem PhysicalPaidRetraction.tail_support_advance
    {A : Matrix (Fin s) (Fin s) K} {b c h : Fin s→K}
    (Q : PhysicalPaidRetraction A b c h) (ha : ∀ i j,i≤j→A i j=0)
    (cut : Fin s) {v : Fin s→K} (support : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0)
    (i : Fin s) (outside : i∉retainedAtOrAfter Q.kept cut) : Q.reduced v i=0 := by
  by_cases keep : i∈Q.kept
  · have early : i<cut := lt_of_not_ge (fun le=>outside (mem_retainedAtOrAfter.mpr ⟨keep,le⟩))
    apply Q.reduced_strict ha i
    intro j before
    apply support
    intro late
    exact (not_le_of_gt (before.trans early)) (mem_retainedAtOrAfter.mp late).2
  · exact Q.support _ _ keep

/-- Strict coordinate restriction of every paid word to an actual
retained tail. Its clock vector is read from the true original
diagonal, **not** obtained from the restricted matrix row sums. -/
theorem PhysicalPaidRetraction.tail_paid_word_read
    {A : Matrix (Fin s) (Fin s) K} {b c h : Fin s→K}
    (Q : PhysicalPaidRetraction A b c h) (ha : ∀ i j,i≤j→A i j=0)
    (cut : Fin s) (e : Fin n ↪o Fin s)
    (exactTail : sliceSlots e=retainedAtOrAfter Q.kept cut)
    (word : List Bool) {v : Fin s→K} (support : ∀ i∉sliceSlots e,v i=0) :
    (∀ i∉sliceSlots e,Q.project (paidStageWord (mat A) (diag c) word v) i=0) ∧
      readPhysical e (Q.project (paidStageWord (mat A) (diag c) word v))=
        paidStageWord (mat (physicalSliceMatrix e Q.reduced)) (diag (readPhysical e c))
          word (readPhysical e v) := by
  have fixed : Q.project v=v := by
    apply Q.fixed
    intro i off
    apply support
    rw [exactTail]
    exact fun there=>off (mem_retainedAtOrAfter.mp there).1
  rw [Q.paid_word,fixed]
  induction word with
  | nil => exact ⟨support,rfl⟩
  | cons head tail ih =>
    let w := paidStageWord Q.reduced (diag c) tail v
    cases head
    · refine ⟨fun i outside=>?_,?_⟩
      · change c i*w i=0
        have zero : w i=0 := ih.1 i outside
        rw [zero,mul_zero]
      · change readPhysical e (diag c w)=
          diag (readPhysical e c)
            (paidStageWord (mat (physicalSliceMatrix e Q.reduced)) (diag (readPhysical e c))
              tail (readPhysical e v))
        rw [←ih.2]
        rfl
    · refine ⟨fun i outside=>?_,?_⟩
      · change Q.reduced w i=0
        have outside' : i∉retainedAtOrAfter Q.kept cut := by rw [←exactTail];exact outside
        apply Q.tail_support_advance ha cut ?_ i outside'
        rw [←exactTail]
        exact ih.1
      · change readPhysical e (Q.reduced w)=
          mat (physicalSliceMatrix e Q.reduced)
            (paidStageWord (mat (physicalSliceMatrix e Q.reduced)) (diag (readPhysical e c))
              tail (readPhysical e v))
        rw [←ih.2]
        exact (readPhysical_mat e Q.reduced ih.1).symm

#print axioms physicalSliceMatrix_strict
#print axioms readPhysical_mat
#print axioms readPhysical_row
#print axioms PhysicalPaidRetraction.tail_paid_word_read

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
