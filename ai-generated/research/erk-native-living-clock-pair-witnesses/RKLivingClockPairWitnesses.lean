module

public import RKFiniteSignedClockPools
public import RKPhysicalClockPairCensus

@[expose] public section

/-! # Separate physical pair witnesses and their signed pool readings -/
namespace RKResearch.Certified.Graded

open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}
variable {b c w : Fin s→K} {a : K}

def physicalLivingClockSlice (c b : Fin s→K) (a : K) : Finset (Fin s) :=
  (physicalWeightSites b).filter (fun i=>c i=a)

theorem mem_physical_living_clock_slice {i : Fin s} :
    i∈physicalLivingClockSlice c b a ↔ b i≠0 ∧ c i=a := by
  simp [physicalLivingClockSlice,mem_physical_weight_sites]

theorem physical_clock_pool_eq_sum_living (c b v : Fin s→K) (a : K) :
    physicalClockPool c (fun i=>b i*v i) a=
      ∑ i∈physicalLivingClockSlice c b a,b i*v i := by
  simp only [physicalClockPool,physicalLivingClockSlice,physicalWeightSites,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases b0 : b i=0 <;> by_cases eq : c i=a <;> simp [b0,eq]

theorem sum_living_clock_counts (c b : Fin s→K) :
    (∑ a∈physicalWeightedClocks c b,(physicalLivingClockSlice c b a).card)=
      (physicalWeightSites b).card := by
  exact (Finset.card_eq_sum_card_image c (physicalWeightSites b)).symm

theorem living_clock_slice_positive (hit : a∈physicalWeightedClocks c b) :
    1≤(physicalLivingClockSlice c b a).card := by
  obtain ⟨i,ci,bi⟩ := mem_physical_weighted_clocks.mp hit
  exact Finset.card_pos.mpr ⟨i,mem_physical_living_clock_slice.mpr ⟨bi,ci⟩⟩

/-- Vanishing of a signed first-head pool cannot cancel a single
nonzero physical head tap by itself. -/
theorem balanced_clock_head_pair
    (hit : a∈physicalWeightedClocks c (fun i=>b i*w i))
    (balance : physicalClockPool c (fun i=>b i*w i) a=0) :
    ∃ i j : Fin s,i≠j ∧ c i=a ∧ c j=a ∧ b i*w i≠0 ∧ b j*w j≠0 := by
  obtain ⟨i,ci,live⟩ := mem_physical_weighted_clocks.mp hit
  by_contra absent
  have off (j : Fin s) (ji : j≠i) (cj : c j=a) : b j*w j=0 := by
    by_contra active
    exact absent ⟨i,j,ji.symm,ci,cj,live,active⟩
  unfold physicalClockPool at balance
  rw [Finset.sum_eq_single i] at balance
  · exact live (by simpa only [ite_eq_left ci] using balance)
  · intro j _ ji
    by_cases cj : c j=a
    · rw [ite_eq_left cj]
      exact off j ji cj
    · rw [ite_eq_right cj]
  · simp

theorem balanced_head_clock_living_count
    (hit : a∈physicalWeightedClocks c (fun i=>b i*w i))
    (balance : physicalClockPool c (fun i=>b i*w i) a=0) :
    2≤(physicalLivingClockSlice c b a).card := by
  obtain ⟨i,j,ij,ci,cj,hi,hj⟩ := balanced_clock_head_pair hit balance
  have sub : ({i,j}:Finset (Fin s))⊆physicalLivingClockSlice c b a := by
    intro k kk
    rcases Finset.mem_insert.mp kk with eq|eq
    · subst k
      exact mem_physical_living_clock_slice.mpr ⟨(mul_ne_zero_iff.mp hi).1,ci⟩
    · have eq' : k=j := Finset.mem_singleton.mp eq
      subst k
      exact mem_physical_living_clock_slice.mpr ⟨(mul_ne_zero_iff.mp hj).1,cj⟩
  have d := Finset.card_le_card sub
  rwa [Finset.card_pair ij] at d

/-- When the scored clock has exactly two live rows, the distinct
head values and nonzero square pool belong to those physical rows,
with no replacement by a numerical representative. -/
theorem balanced_exact_live_pair_second
    (hit : a∈physicalWeightedClocks c (fun i=>b i*w i))
    (balance : physicalClockPool c (fun i=>b i*w i) a=0)
    (two : (physicalLivingClockSlice c b a).card=2)
    (mass : physicalClockPool c b a≠0) :
    ∃ i j : Fin s,i≠j ∧ physicalLivingClockSlice c b a={i,j} ∧
      w i≠w j ∧ physicalClockPool c (fun i=>b i*(w i)^2) a≠0 := by
  obtain ⟨i,j,ij,ci,cj,hi,hj⟩ := balanced_clock_head_pair hit balance
  have sub : ({i,j}:Finset (Fin s))⊆physicalLivingClockSlice c b a := by
    intro k kk
    rcases Finset.mem_insert.mp kk with eq|eq
    · subst k
      exact mem_physical_living_clock_slice.mpr ⟨(mul_ne_zero_iff.mp hi).1,ci⟩
    · have eq' : k=j := Finset.mem_singleton.mp eq
      subst k
      exact mem_physical_living_clock_slice.mpr ⟨(mul_ne_zero_iff.mp hj).1,cj⟩
  have pair : physicalLivingClockSlice c b a={i,j} := (Finset.eq_of_subset_of_card_le sub
    (by rw [two,Finset.card_pair ij])).symm
  rw [physical_clock_pool_eq_sum_living,pair,Finset.sum_pair ij] at balance
  have originalMass : physicalClockPool c b a=b i+b j := by
    have localMass := physical_clock_pool_eq_sum_living c b (fun _=>1) a
    simp only [mul_one,pair,Finset.sum_pair ij] at localMass
    exact localMass
  have h := signed_head_pair_second_nonzero _ _ _ _ balance
    (by rwa [←originalMass]) (mul_ne_zero_iff.mp hi).2 (mul_ne_zero_iff.mp hj).2
  refine ⟨i,j,ij,pair,h.1,?_⟩
  rw [physical_clock_pool_eq_sum_living,pair,Finset.sum_pair ij]
  exact h.2

#print axioms balanced_clock_head_pair
#print axioms balanced_exact_live_pair_second

end
end RKResearch.Certified.Graded
end
