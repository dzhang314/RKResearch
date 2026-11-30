module
public import RKCert.ReviewedNative.GradedColumns

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K}

/-- An original row whose reads are zero strictly after i sees
zero strict transpose advance there. No reversed tableau order
and no new normalization of the diagonal are involved. -/
theorem strict_transpose_zero_at_support_ceiling
    (ha : ∀ i j,i≤j→A i j=0) {v : Fin s→K} {i : Fin s}
    (later : ∀ j,i<j → v j=0) :
    mat A.transpose v i=0 := by
  change (∑ j,A j i*v j)=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases above : i<j
  · rw [later j above,mul_zero]
  · rw [ha j i (le_of_not_gt above),zero_mul]

/-- The actual reverse-first nonzero physical read, not a chosen
representative of a clock pool. -/
theorem exists_strict_transpose_support_ceiling
    (ha : ∀ i j,i≤j→A i j=0) {v : Fin s→K} (nonzero : v≠0) :
    ∃ i : Fin s,v i≠0 ∧ (∀ j,i<j → v j=0) ∧ mat A.transpose v i=0 := by
  classical
  let S := Finset.univ.filter (fun i : Fin s=>v i≠0)
  have all : S.Nonempty := by
    by_contra no
    apply nonzero
    ext i
    by_contra h
    exact no ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let t := S.max' all
  have hit : t∈S := Finset.max'_mem _ _
  have absent (j : Fin s) (gt : t<j) : v j=0 := by
    by_contra nz
    have hS : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩
    exact (not_le_of_gt gt) (Finset.le_max' _ _ hS)
  exact ⟨t,(Finset.mem_filter.mp hit).2,absent,strict_transpose_zero_at_support_ceiling ha absent⟩

/-- A causal strict transpose equation with one true fixed clock
factor is impossible on a nonzero vector supported away from that
zero clock. The scalar multiplying the advance may be arbitrary. -/
theorem strict_transpose_diagonal_supported_zero
    (ha : ∀ i j,i≤j→A i j=0) (a : K) (c v : Fin s→K)
    (one_side : ∀ i,c i=0 → v i=0)
    (eq : a • mat A.transpose v=diag c v) : v=0 := by
  by_contra nonzero
  obtain ⟨i,vi,_,z⟩ := exists_strict_transpose_support_ceiling ha nonzero
  have e := congrFun eq i
  rw [Pi.smul_apply,smul_eq_mul,z,mul_zero,diag_apply] at e
  exact vi (one_side i ((mul_eq_zero.mp e.symm).resolve_right vi))

#print axioms strict_transpose_zero_at_support_ceiling
#print axioms exists_strict_transpose_support_ceiling
#print axioms strict_transpose_diagonal_supported_zero

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
