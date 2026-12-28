module
public import RKCert.ReviewedNative.Chronological.PhysicalCuts

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open scoped Classical
noncomputable section

/-- Good cells, extended by false beyond the physical block. -/
def goodAt (c : ℕ) (good : ℕ→Prop) (i : ℕ) : Prop := i < c ∧ good i

def runStarts (c : ℕ) (good : ℕ→Prop) : Finset ℕ :=
  (Finset.range c).filter (fun i=>good i ∧ (i=0∨¬good (i-1)))

theorem mem_runStarts (c : ℕ) (good : ℕ→Prop) (i : ℕ) :
    i∈runStarts c good↔i < c ∧ good i ∧ (i=0∨¬good (i-1)) := by
  simp [runStarts]

theorem runEnd_exists (c : ℕ) (good : ℕ→Prop) (i : ℕ) :
    ∃ k,i≤k ∧ ¬goodAt c good k :=
  ⟨max i c,le_max_left _ _,fun h=>not_lt_of_ge (le_max_right _ _) h.1⟩

def runEnd (c : ℕ) (good : ℕ→Prop) (i : ℕ) : ℕ :=
  Nat.find (runEnd_exists c good i)

theorem runEnd_spec (c : ℕ) (good : ℕ→Prop) (i : ℕ) :
    i≤runEnd c good i ∧ ¬goodAt c good (runEnd c good i) :=
  Nat.find_spec (runEnd_exists c good i)

theorem runEnd_le (c : ℕ) (good : ℕ→Prop) (i : ℕ) (hi : i≤c) :
    runEnd c good i≤c :=
  Nat.find_min' (runEnd_exists c good i) ⟨hi,fun h=>lt_irrefl _ h.1⟩

theorem runEnd_good (c : ℕ) (good : ℕ→Prop) (i k : ℕ)
    (hi : i≤k) (hk : k < runEnd c good i) : goodAt c good k := by
  by_contra h
  exact Nat.find_min (runEnd_exists c good i) hk ⟨hi,h⟩

theorem runEnd_strict (c : ℕ) (good : ℕ→Prop) (i : ℕ) (hi : i∈runStarts c good) :
    i < runEnd c good i := by
  have hs := (mem_runStarts c good i).mp hi
  have h := runEnd_spec c good i
  by_contra hn
  have he : i=runEnd c good i := by omega
  exact h.2 (he ▸ ⟨hs.1,hs.2.1⟩)

def runCells (c : ℕ) (good : ℕ→Prop) (i : ℕ) : Finset ℕ :=
  Finset.Ico i (runEnd c good i)

theorem runCells_good (c : ℕ) (good : ℕ→Prop) (i k : ℕ) (hk : k∈runCells c good i) :
    goodAt c good k := by
  have hh := Finset.mem_Ico.mp hk
  exact runEnd_good c good i k hh.1 hh.2

theorem exists_run_of_good (c : ℕ) (good : ℕ→Prop) (k : ℕ) (hk : goodAt c good k) :
    ∃ i∈runStarts c good,k∈runCells c good i := by
  have he : ∃ i,i≤k ∧ ∀ l,i≤l→l≤k→goodAt c good l := by
    refine ⟨k,le_rfl,?_⟩
    intro l hl hk'
    rwa [show l=k by omega]
  let i := Nat.find he
  have hi := Nat.find_spec he
  have hgood := hi.2 i le_rfl hi.1
  have hstart : i∈runStarts c good := by
    apply (mem_runStarts c good i).mpr
    refine ⟨hgood.1,hgood.2,?_⟩
    by_cases h0 : i=0
    · exact Or.inl h0
    · right
      intro hv
      have hn : (i-1) < Nat.find he := by change (i-1) < i; omega
      apply Nat.find_min he hn
      refine ⟨by omega,?_⟩
      intro l hli hlk
      by_cases hiel : i≤l
      · exact hi.2 l hiel hlk
      · have hh : l=(i-1) := by omega
        exact ⟨lt_of_le_of_lt hlk hk.1,hh.symm ▸ hv⟩
  refine ⟨i,hstart,Finset.mem_Ico.mpr ⟨hi.1,?_⟩⟩
  by_contra hn
  have hspec := runEnd_spec c good i
  exact hspec.2 (hi.2 _ hspec.1 (le_of_not_gt hn))

theorem run_unique (c : ℕ) (good : ℕ→Prop) (i j k : ℕ)
    (hi : i∈runStarts c good) (hj : j∈runStarts c good)
    (hki : k∈runCells c good i) (hkj : k∈runCells c good j) : i=j := by
  have hki' := Finset.mem_Ico.mp hki
  have hkj' := Finset.mem_Ico.mp hkj
  rcases lt_trichotomy i j with h|h|h
  · have hg := runEnd_good c good i (j-1) (by omega) (by omega)
    have hs := (mem_runStarts c good j).mp hj
    rcases hs.2.2 with h0|hn
    · omega
    · exact (hn hg.2).elim
  · exact h
  · have hg := runEnd_good c good j (i-1) (by omega) (by omega)
    have hs := (mem_runStarts c good i).mp hi
    rcases hs.2.2 with h0|hn
    · omega
    · exact (hn hg.2).elim

/-- Each additional run has a distinct omitted predecessor. -/
theorem runStarts_card_le (c : ℕ) (good : ℕ→Prop) :
    (runStarts c good).card≤1+((Finset.range c).filter (fun i=>¬good i)).card := by
  let S := runStarts c good
  let T := (Finset.range c).filter (fun i=>¬good i)
  have h : (S.erase 0).card≤T.card := by
    apply Finset.card_le_card_of_injOn (fun i=>i-1)
    · intro i hi
      have hs := Finset.mem_erase.mp hi
      have hg := (mem_runStarts c good i).mp hs.2
      change (i-1)∈T
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hg.2.2.resolve_left hs.1⟩
    · intro i hi j hj he
      have hi' := (Finset.mem_erase.mp hi).1
      have hj' := (Finset.mem_erase.mp hj).1
      change i-1=j-1 at he
      omega
  by_cases h0 : 0∈S
  · rw [Finset.card_erase_of_mem h0] at h
    change S.card≤1+T.card
    omega
  · rw [Finset.erase_eq_of_notMem h0] at h
    change S.card≤1+T.card
    omega

/-- Every good cell belongs to exactly one maximal good run.
Thus the sum of the actual run contributions partitions the good
cells without double counting. -/
theorem sum_runCells {M : Type*} [AddCommMonoid M] (c : ℕ) (good : ℕ→Prop) (f : ℕ→M) :
    (∑ i∈runStarts c good,∑ k∈runCells c good i,f k)=
      ∑ k∈(Finset.range c).filter good,f k := by
  have he (i : ℕ) : (∑ k∈runCells c good i,f k)=
      ∑ k∈Finset.range c,if k∈runCells c good i then f k else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun hk=>⟨(runCells_good c good i k hk).1,hk⟩,fun hk=>hk.2⟩
  simp only [he]
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hg : good k
  · rw [if_pos hg]
    obtain ⟨i,hi,hki⟩ := exists_run_of_good c good k ⟨Finset.mem_range.mp hk,hg⟩
    rw [Finset.sum_eq_single i]
    · rw [if_pos hki]
    · intro j hj hji
      rw [if_neg (fun hkj=>hji (run_unique c good j i k hj hi hkj hki))]
    · exact fun hn=>(hn hi).elim
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (fun hki=>hg (runCells_good c good i k hki).2)]

/-- The two-unit fee of every omitted cell pays for the next run.
The only unpaid constant is two for the initial run in each block. -/
theorem block_run_fee_budget {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c : ℕ) (good : ℕ→Prop) (fee : ℕ→ℕ) (cost : ℕ→F)
    (homit : ∀ k < c,¬good k→fee k=2)
    (hcost : ∀ i∈runStarts c good,cost i≤2+(∑ k∈runCells c good i,(fee k:F))) :
    (∑ i∈runStarts c good,cost i)≤2+∑ k∈Finset.range c,(fee k:F) := by
  have h := Finset.sum_le_sum hcost
  rw [Finset.sum_add_distrib,sum_runCells,Finset.sum_const,nsmul_eq_mul] at h
  have hn := runStarts_card_le c good
  have hb : (∑ k∈(Finset.range c).filter (fun i=>¬good i),(fee k:F))=
      2*((Finset.range c).filter (fun i=>¬good i)).card := by
    rw [show (∑ k∈(Finset.range c).filter (fun i=>¬good i),(fee k:F))=
      ∑ k∈(Finset.range c).filter (fun i=>¬good i),(2:F) from Finset.sum_congr rfl (by
        intro k hk
        have hh := Finset.mem_filter.mp hk
        rw [homit k (Finset.mem_range.mp hh.1) hh.2]
        norm_num),Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hc : (∑ k∈(Finset.range c).filter good,(fee k:F))+
      (∑ k∈(Finset.range c).filter (fun i=>¬good i),(fee k:F))=
      ∑ k∈Finset.range c,(fee k:F) := Finset.sum_filter_add_sum_filter_not _ _ _
  rw [hb] at hc
  have hnc : ((runStarts c good).card:F)≤1+(((Finset.range c).filter (fun i=>¬good i)).card:F) := by exact_mod_cast hn
  calc
    _ ≤ _ := h
    _ ≤ (1+(((Finset.range c).filter (fun i=>¬good i)).card:F))*2+∑ k∈(Finset.range c).filter good,(fee k:F) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hnc (by norm_num)) _
    _ = 2+∑ k∈Finset.range c,(fee k:F) := by rw [← hc]; ring

end
end RKResearch.Certified.Graded.Chronological
