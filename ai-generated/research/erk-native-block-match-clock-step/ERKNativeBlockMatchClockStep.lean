module
public import RKCert.NodalHermiteRank

@[expose] public section
namespace RKCert.Endpoint

open scoped Classical
variable {K : Type*} [Field K] {s : ℕ}

/-- A newly unmatchable clock fibre has the clock of the one
literal row newly measured. No invariance of the core is needed. -/
theorem clock_of_first_failed_actual_read {c v : Fin s → K}
    {U : Submodule K (Fin s → K)} {a : K} (i : Fin s)
    (prior : blockMatch c v U a i.val)
    (afterFail : ¬blockMatch c v U a (i.val+1)) :
    c i=a := by
  by_contra off
  obtain ⟨u,mem,read⟩ := prior
  refine afterFail ⟨u,mem,fun j hj atA=>?_⟩
  have le : j.val ≤ i.val := Nat.le_of_lt_succ hj
  have ne : j.val≠i.val := fun e=>off ((Fin.ext e : j=i) ▸ atA)
  exact read j (lt_of_le_of_ne le ne) atA

theorem blockMatch_of_earlier_prefix {c v : Fin s → K}
    {U : Submodule K (Fin s → K)} {a : K} {n m : ℕ} (le : n≤m)
    (h : blockMatch c v U a m) : blockMatch c v U a n := by
  obtain ⟨w,mem,read⟩ := h
  exact ⟨w,mem,fun i hi=>read i (lt_of_lt_of_le hi le)⟩

theorem blockMatch_at_empty_prefix (c v : Fin s → K)
    (U : Submodule K (Fin s → K)) (a : K) : blockMatch c v U a 0 :=
  ⟨0,U.zero_mem,fun _ hi=>False.elim ((Nat.not_lt_zero _) hi)⟩

theorem exists_first_failed_actual_read {c v : Fin s → K}
    {U : Submodule K (Fin s → K)} {a : K} {n : ℕ}
    (fail : ¬blockMatch c v U a n) :
    ∃ k,k < n ∧ blockMatch c v U a k ∧ ¬blockMatch c v U a (k+1) := by
  induction n with
  | zero => exact (fail (blockMatch_at_empty_prefix c v U a)).elim
  | succ n ih =>
    by_cases old : blockMatch c v U a n
    · exact ⟨n,Nat.lt_succ_self _,old,fail⟩
    · obtain ⟨k,small,clear,lose⟩ := ih old
      exact ⟨k,small.trans (Nat.lt_succ_self _),clear,lose⟩

#print axioms clock_of_first_failed_actual_read
#print axioms exists_first_failed_actual_read

end RKCert.Endpoint
end
