module
public import RKCert.ReviewedNative.TerminalCapacity
public import RKCert.ReviewedNative.ReverseMeasuredCapacity

@[expose] public section
namespace RKResearch.Certified.Graded.Reverse

open RKResearch Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {s p j n : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- Exact actual paid reverse capacity with one absent physical axis.
The two reverse flags fill the marked slice, not the full annihilator. -/
structure MeasuredMarkedReverseCapacity (A : Matrix (Fin s) (Fin s) K)
    (b : Fin s→K) (j n : ℕ) (t : Fin s) : Prop where
  stageCount : s=finrank K (treeSpace A j)+n+1
  backFull : back A b n=zeroAt (annih (treeSpace A j)) t
  primitiveFull : primitiveBack A b n=zeroAt (annih (treeSpace A j)) t
  flagExact : ∀ k≤n,finrank K (back A b k)=k ∧ back A b k=primitiveBack A b k

/-- A genuinely last-active unit endpoint, already missing from the
forward space, accounts for exactly one paid reverse dimension.
The marked room need not be inferred from full reverse saturation. -/
theorem actual_reverse_capacity_marked_measured
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder p A b)
    (pay : j+n+2≤p)
    {t : Fin s} (last : LastActive b t) (first : firstSeed A b=0)
    (outside : coordinate (K:=K) t∉treeSpace A j)
    (capacity : s≤finrank K (treeSpace A j)+n+1) :
    MeasuredMarkedReverseCapacity A b j n t := by
  let N := zeroAt (annih (treeSpace A j)) t
  have full := finrank_annih (treeSpace A j)
  rw [Fintype.card_fin] at full
  have terminal := finrank_zeroAt_annih (treeSpace A j) t outside
  change finrank K N+1=finrank K (annih (treeSpace A j)) at terminal
  have inc : primitiveBack A b n≤N := by
    intro v hv
    exact mem_zeroAt.mpr ⟨primitiveBack_annih ho j n pay hv,
      mem_tailZero.mp (last.primitiveBack_tail strict first n hv) t le_rfl⟩
  have low := back_finrank strict ho n (by omega)
  rw [first_dim_zero first,zero_add] at low
  have range : back A b n≤N := (back_le_primitiveBack n).trans inc
  have d := Submodule.finrank_mono range
  have dim : finrank K N=n := by omega
  have eq : back A b n=N := Submodule.eq_of_le_of_finrank_le range (by omega)
  have peq : primitiveBack A b n=N := by
    apply le_antisymm inc
    rw [←eq]
    exact back_le_primitiveBack n
  refine ⟨by omega,eq,peq,?_⟩
  intro k hk
  have gain := primitiveBack_interval strict ho k (n-k) (by omega)
  rw [show k+(n-k)=n by omega,peq,dim] at gain
  have klow := back_finrank strict ho k (by omega)
  rw [first_dim_zero first,zero_add] at klow
  have step := back_le_primitiveBack (A:=A) (b:=b) k
  have mono := Submodule.finrank_mono step
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_le step (by omega)⟩

#print axioms actual_reverse_capacity_marked_measured

end
end RKResearch.Certified.Graded.Reverse
end
