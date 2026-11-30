module
public import RKCert.ReviewedNative.ERK11NativeDetectorFill

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11BudgetFive
open scoped Matrix BigOperators Classical

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- Include the actual endpoint clock, unlike `charged` for positive
ordinary tap visibility. -/
def allPoolSites (ℓ y v : Fin s→K) : Finset K := by
  classical
  exact (Finset.univ.image y).filter (fun z=>clockCharge ℓ y v z≠0)

lemma allPoolMoment_grouped (ℓ y v : Fin s→K) (r : ℕ) :
    clockMoment ℓ y v r=∑ z∈allPoolSites ℓ y v,clockCharge ℓ y v z*z^r := by
  classical
  let S : Finset K := Finset.univ.image y
  have e : clockMoment ℓ y v r = ∑ z∈S,clockCharge ℓ y v z*z^r := by
    simp only [clockMoment,clockCharge,row_apply,dotProduct,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (y i)]
    · simp [clockPart]; ring
    · intro z hz zne
      simp [clockPart,Ne.symm zne]
    · intro no
      exact (no (Finset.mem_image_of_mem y (Finset.mem_univ i))).elim
  rw [e]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz ns
  have hz0 : clockCharge ℓ y v z=0 := by
    by_contra a
    exact ns (Finset.mem_filter.mpr ⟨hz,a⟩)
  rw [hz0,zero_mul]

lemma clockPool_live_witness {ℓ y v : Fin s→K} {z : K}
    (nz : clockCharge ℓ y v z≠0) : ∃ i,y i=z ∧ ℓ i * v i≠0 := by
  classical
  by_contra no
  apply nz
  simp only [clockCharge,row_apply,dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases eq : y i=z
  · have hz : ℓ i*v i=0 := by
      by_contra bad
      exact no ⟨i,eq,bad⟩
    simpa only [clockPart,if_pos eq] using hz
  · simp only [clockPart,if_neg eq,mul_zero]

/-- The signed fibres may include zero clock and arbitrary repeated
physical nodes. Consecutive tests including the constant suffice. -/
theorem clock_pools_zero_of_moments (b c v : Fin s→K) (n : ℕ)
    (few : (allPoolSites b c v).card≤n)
    (marks : ∀ k<n,clockMoment b c v k=0) : ∀ z,clockCharge b c v z=0 := by
  classical
  have t (k : ℕ) (lt : k<n) :
      (∑ z∈allPoolSites b c v,clockCharge b c v z*z^k)=0 := by
    rw [←allPoolMoment_grouped]
    exact marks k lt
  have all := detect_with_constant (allPoolSites b c v) (clockCharge b c v) n few t
  intro z
  by_contra nz
  obtain ⟨i,ci,_⟩ := clockPool_live_witness nz
  exact nz (all z (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,ci⟩,nz⟩))

/-- Every nonzero candidate b-tap in a balanced clock pool needs a
second nonzero physical tap at the same label. No sign is assumed. -/
theorem zero_clock_pool_has_other {b c v : Fin s→K} {a : K} {i : Fin s}
    (zero : clockCharge b c v a=0) (atA : c i=a) (tap : b i*v i≠0) :
    ∃ j : Fin s,j≠i ∧ c j=a ∧ b j*v j≠0 := by
  classical
  by_contra only
  have eq : clockCharge b c v a=b i*v i := by
    rw [clockCharge,row_apply,dotProduct,Finset.sum_eq_single i]
    · simp [clockPart,atA]
    · intro j _ different
      by_cases cj : c j=a
      · have bz : b j*v j=0 := by
          by_contra nonzero
          exact only ⟨j,different,cj,nonzero⟩
        simpa only [clockPart,if_pos cj] using bz
      · simp [clockPart,cj]
    · simp
  exact tap (eq.symm.trans zero)

def activeProduct (b v : Fin s→K) : Finset (Fin s) :=
  Finset.univ.filter (fun i=>b i*v i≠0)

lemma mem_activeProduct {b v : Fin s→K} {i : Fin s} :
    i∈activeProduct b v ↔ b i*v i≠0 := by
  classical
  simp [activeProduct]

theorem balanced_touched_clock_count (b c v : Fin s→K)
    (balanced : ∀ z,clockCharge b c v z=0) :
    2*((activeProduct b v).image c).card≤(activeProduct b v).card := by
  classical
  let T := activeProduct b v
  let U := T.image c
  have partition : T.card=∑ z∈U,(T.filter (fun i=>c i=z)).card :=
    Finset.card_eq_sum_card_image c T
  change 2*U.card≤T.card
  rw [partition,show 2*U.card=∑ _z∈U,(2:ℕ) by simp [Nat.mul_comm]]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨i,hi,ci⟩ := Finset.mem_image.mp hz
  obtain ⟨j,different,cj,jlive⟩ := zero_clock_pool_has_other (balanced z) ci (mem_activeProduct.mp hi)
  exact Finset.one_lt_card.mpr ⟨j,Finset.mem_filter.mpr ⟨mem_activeProduct.mpr jlive,cj⟩,
    i,Finset.mem_filter.mpr ⟨hi,ci⟩,different⟩

theorem allPoolSites_subset_slots {b c v : Fin s→K} {S : Finset (Fin s)}
    (support : ∀ i∉S,v i=0) : allPoolSites b c v⊆S.image c := by
  classical
  intro z hz
  obtain ⟨i,ci,bi⟩ := clockPool_live_witness (Finset.mem_filter.mp hz).2
  have tap := (mul_ne_zero_iff.mp bi).2
  exact Finset.mem_image.mpr ⟨i,by by_contra absent; exact tap (support i absent),ci⟩

/-- Three genuinely testable backward pools, from five possible
physical slots containing two distinct-clock known living slots.
The actual values at the protected slots may vanish. -/
theorem protected_five_three_pools (b h c v : Fin s→K) (S : Finset (Fin s))
    (size : S.card≤5) (support : ∀ i∉S,v i=0)
    {p q : Fin s} (pS : p∈S) (qS : q∈S) (bp : b p≠0) (bq : b q≠0) (different : c p≠c q)
    (balanced : ∀ z,clockCharge b c v z=0) :
    (allPoolSites h c v).card≤3 := by
  classical
  let R := S.filter (fun i=>b i=0)
  let L := S.filter (fun i=>b i≠0)
  let T := activeProduct b v
  let U := T.image c
  have part : R.card+L.card=S.card := Finset.card_filter_add_card_filter_not (fun i=>b i=0)
  have pL : p∈L := Finset.mem_filter.mpr ⟨pS,bp⟩
  have qL : q∈L := Finset.mem_filter.mpr ⟨qS,bq⟩
  have pq : p≠q := fun eq=>different (congrArg c eq)
  have two : 1<L.card := Finset.one_lt_card.mpr ⟨p,pL,q,qL,pq⟩
  have tl : T⊆L := by
    intro i hi
    obtain ⟨li,vi⟩ := mul_ne_zero_iff.mp (mem_activeProduct.mp hi)
    exact Finset.mem_filter.mpr ⟨by by_contra absent; exact vi (support i absent),li⟩
  have tc : T.card≤L.card := Finset.card_le_card tl
  have paid := balanced_touched_clock_count b c v balanced
  change 2*U.card≤T.card at paid
  have cover : allPoolSites h c v⊆ R.image c∪U := by
    intro z hz
    obtain ⟨i,ci,nz⟩ := clockPool_live_witness (Finset.mem_filter.mp hz).2
    have vi := (mul_ne_zero_iff.mp nz).2
    have iS : i∈S := by by_contra absent;exact vi (support i absent)
    by_cases bi : b i=0
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨iS,bi⟩,ci⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,mem_activeProduct.mpr (mul_ne_zero bi vi),ci⟩)
  have rh : (R.image c).card≤R.card := Finset.card_image_le
  have le := (Finset.card_le_card cover).trans (Finset.card_union_le (R.image c) U)
  by_cases small : R.card≤2
  · omega
  · have r3 : R.card=3 := by omega
    have l2 : L.card=2 := by omega
    have pairIn : {p,q}⊆L := by
      intro i hi
      rcases Finset.mem_insert.mp hi with e | e
      · rwa [e]
      · rw [Finset.mem_singleton.mp e]
        exact qL
    have pairEq : {p,q}=L := Finset.eq_of_subset_of_card_le pairIn (by rw [l2];simp [pq])
    have inj {i j : Fin s} (il : i∈L) (jl : j∈L) (equal : c i=c j) : i=j := by
      rw [←pairEq] at il jl
      simp only [Finset.mem_insert,Finset.mem_singleton] at il jl
      rcases il with rfl|rfl <;> rcases jl with rfl|rfl
      · rfl
      · exact (different equal).elim
      · exact (different equal.symm).elim
      · rfl
    have zt : T=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j,nj,cj,jtap⟩ := zero_clock_pool_has_other (balanced (c i)) rfl (mem_activeProduct.mp hi)
      exact nj (inj (tl (mem_activeProduct.mpr jtap)) (tl hi) cj)
    have uu : U.card=0 := by simp [U,zt]
    omega

/-- Literal paid five ordinary tests first clear the signed b-pools,
then the protected count licenses exactly the three backward tests. -/
theorem protected_paid_pools_zero (b h c v : Fin s→K) (S : Finset (Fin s))
    (size : S.card≤5) (support : ∀ i∉S,v i=0)
    {p q : Fin s} (pS : p∈S) (qS : q∈S) (bp : b p≠0) (bq : b q≠0) (different : c p≠c q)
    (bm : ∀ k<5,clockMoment b c v k=0) (hm : ∀ k<3,clockMoment h c v k=0) :
    (∀ z,clockCharge b c v z=0) ∧ (∀ z,clockCharge h c v z=0) := by
  have bFew : (allPoolSites b c v).card≤5 :=
    (Finset.card_le_card (allPoolSites_subset_slots support)).trans (Finset.card_image_le.trans size)
  have b0 := clock_pools_zero_of_moments b c v 5 bFew bm
  exact ⟨b0,clock_pools_zero_of_moments h c v 3
    (protected_five_three_pools b h c v S size support pS qS bp bq different b0) hm⟩

#print axioms clock_pools_zero_of_moments
#print axioms zero_clock_pool_has_other
#print axioms balanced_touched_clock_count
#print axioms protected_five_three_pools
#print axioms protected_paid_pools_zero

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
