module
public import ERKNativeBlockMatchClockStep

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
variable {K : Type*} [Field K] {s : ℕ}

/-- If one of two literal measured reads eventually fails, select
the true first original row of either failure. At its input both
reads clear, including on repeated clock mates. -/
theorem literal_first_of_two_block_match_failures
    {c v w : Fin s→K} {U : Submodule K (Fin s→K)} {a : K} (last : Fin s)
    (fails : ¬(blockMatch c v U a last.val ∧ blockMatch c w U a last.val)) :
    ∃ i o : Fin s,o ≤ last ∧ o.val=i.val+1 ∧ c i=a ∧
      blockMatch c v U a i.val ∧ blockMatch c w U a i.val ∧
      ¬(blockMatch c v U a o.val ∧ blockMatch c w U a o.val) := by
  let Both (n : ℕ) := blockMatch c v U a n ∧ blockMatch c w U a n
  have first (n : ℕ) (bad : ¬Both n) : ∃ k : ℕ,k<n ∧ Both k ∧ ¬Both (k+1) := by
    induction n with
    | zero =>
      exact (bad ⟨blockMatch_at_empty_prefix c v U a,blockMatch_at_empty_prefix c w U a⟩).elim
    | succ n ih =>
      by_cases clear : Both n
      · exact ⟨n,Nat.lt_succ_self _,clear,bad⟩
      · obtain ⟨k,kn,old,new⟩ := ih clear
        exact ⟨k,kn.trans (Nat.lt_succ_self _),old,new⟩
  obtain ⟨k,kl,⟨ov,ow⟩,ne⟩ := first last.val fails
  let i : Fin s := ⟨k,kl.trans last.isLt⟩
  let o : Fin s := ⟨k+1,(Nat.succ_le_of_lt kl).trans_lt last.isLt⟩
  have label : c i=a := by
    by_cases still : blockMatch c v U a o.val
    · exact clock_of_first_failed_actual_read i ow (fun later=>ne ⟨still,later⟩)
    · exact clock_of_first_failed_actual_read i ov still
  exact ⟨i,o,Nat.succ_le_of_lt kl,rfl,label,ov,ow,ne⟩

#print axioms literal_first_of_two_block_match_failures
end RKCert.Endpoint
end
