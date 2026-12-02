module

public import RKLivingClockPairWitnesses

@[expose] public section

/-! # Exact original physical head taps, with no third living row -/
namespace RKResearch.Certified.Graded

open scoped BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}
variable {c b w : Fin s→K} {a : K}

/-- The two signed first-head taps are the two original living rows.
A third physical row can have the same numerical clock, but then
its individual output weight is zero. -/
theorem exact_living_pair_original_head_reads
    (hit : a∈physicalWeightedClocks c (fun i=>b i*w i))
    (first : physicalClockPool c (fun i=>b i*w i) a=0)
    (two : (physicalLivingClockSlice c b a).card=2)
    (score : physicalClockPool c b a≠0) :
    ∃ i j : Fin s,i≠j ∧ c i=a ∧ c j=a ∧ b i*w i≠0 ∧ b j*w j≠0 ∧
      w i≠w j ∧ physicalLivingClockSlice c b a={i,j} := by
  obtain ⟨i,j,ij,ci,cj,hi,hj⟩ := balanced_clock_head_pair hit first
  have sub : ({i,j}:Finset (Fin s))⊆physicalLivingClockSlice c b a := by
    intro k kk
    rcases Finset.mem_insert.mp kk with eq|eq
    · subst k
      exact mem_physical_living_clock_slice.mpr ⟨(mul_ne_zero_iff.mp hi).1,ci⟩
    · have kJ : k=j := Finset.mem_singleton.mp eq
      subst k
      exact mem_physical_living_clock_slice.mpr ⟨(mul_ne_zero_iff.mp hj).1,cj⟩
  have fibre : physicalLivingClockSlice c b a={i,j} := (Finset.eq_of_subset_of_card_le sub
    (by rw [two,Finset.card_pair ij])).symm
  have sumMass : physicalClockPool c b a=b i+b j := by
    have v := physical_clock_pool_eq_sum_living c b (fun _=>(1:K)) a
    simpa only [mul_one,fibre,Finset.sum_pair ij] using v
  have balanced : b i*w i+b j*w j=0 := by
    rw [physical_clock_pool_eq_sum_living,fibre,Finset.sum_pair ij] at first
    exact first
  have pair := signed_head_pair_second_nonzero _ _ _ _ balanced
    (by rwa [←sumMass]) (mul_ne_zero_iff.mp hi).2 (mul_ne_zero_iff.mp hj).2
  exact ⟨i,j,ij,ci,cj,hi,hj,pair.1,fibre⟩

/-- A living original zero-head read rules out a genuine exact pair
at that clock. This applies to the literal origin when F4 is paid. -/
theorem living_quiet_row_rules_out_exact_head_pair
    {o : Fin s} (live : b o≠0) (label : c o=a) (quiet : w o=0)
    (first : physicalClockPool c (fun i=>b i*w i) a=0)
    (two : (physicalLivingClockSlice c b a).card=2)
    (score : physicalClockPool c b a≠0) :
    a∉physicalWeightedClocks c (fun i=>b i*w i) := by
  intro hit
  obtain ⟨i,j,_,_,_,hi,hj,_,pair⟩ := exact_living_pair_original_head_reads hit first two score
  have inside := mem_physical_living_clock_slice.mpr ⟨live,label⟩
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at inside
  rcases inside with eq|eq
  · exact hi (by rw [←eq,quiet,mul_zero])
  · exact hj (by rw [←eq,quiet,mul_zero])

#print axioms exact_living_pair_original_head_reads
#print axioms living_quiet_row_rules_out_exact_head_pair

end
end RKResearch.Certified.Graded
end
