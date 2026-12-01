module
public import ERKNativePhysicalZeroColumnSeed
public import ERK12WidthEighteenMinimumProtectedAligned
public import RKCert.ReviewedNative.ERKOrderTwelveEndpoint

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse WeightedNative RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem minimum_column_entries_zero {p : Fin 18}
    (dead : mat A (coordinate (K:=K) p)=0) : ∀ i,A i p=0 := by
  classical
  intro i
  have atI := congrFun dead i
  change row (A i) (coordinate (K:=K) p)=0 at atI
  rwa [row_coordinate] at atI

/-- An original raw stage cannot be wholly unused at minimum width.
Only this true raw deletion transfers ordinary rooted order. -/
theorem actual_width_eighteen_dead_raw_column_false
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    (p : Fin 18) (raw : b p=0) (dead : mat A (coordinate (K:=K) p)=0) : False := by
  classical
  let S := (Finset.univ : Finset (Fin 18)).erase p
  have card : S.card=17 := by
    simp [S,Finset.card_erase_of_mem (Finset.mem_univ p)]
  have out (i : Fin 18) (no : i∉S) : i=p := by
    by_contra n
    exact no (by simp [S,n])
  have clear : PhysicalCropNoInput S A := by
    intro i _ j no
    rw [out j no]
    exact minimum_column_entries_zero dead i
  have weights : ∀ i∉S,b i=0 := fun i no=>by rw [out i no]; exact raw
  have paid := physical_crop_ordinary_order S card clear weights ho
  exact (by decide : ¬18≤17) (paid.erk_order_twelve_stages_field (physical_crop_strict S card strict))

/-- A nonterminal unit donor cannot be a zero column in the aligned
minimum chart. The two omitted rows have zero beta weights and
dead columns. This transfers exact shift-one order, not ordinary
order, while preserving every genuine quadratic h label. -/
theorem actual_minimum_dead_nonterminal_unit_column_false
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (p : Fin 18) (different : p≠t) (unit : nodes A p=1)
    (dead : mat A (coordinate (K:=K) p)=0) : False := by
  classical
  let β := mat A.transpose b
  let S := ((Finset.univ : Finset (Fin 18)).erase p).erase t
  have cardOne : ((Finset.univ : Finset (Fin 18)).erase p).card=17 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ p)]
  have tMember : t∈(Finset.univ : Finset (Fin 18)).erase p := by simp [Ne.symm different]
  have card : S.card=16 := by
    change ((Finset.univ.erase p).erase t).card=16
    rw [Finset.card_erase_of_mem tMember,cardOne]
  have P := actual_minimum_protected_aligned strict ho last D
  have omitted (i : Fin 18) (no : i∉S) : i=p∨i=t := by
    by_contra! n
    exact no (by simp [S,n.1,n.2])
  have noCol (i : Fin 18) (no : i∉S) : ∀ j,A j i=0 := by
    rcases omitted i no with rfl|rfl
    · exact minimum_column_entries_zero dead
    · intro j
      rw [P.lastPhysical]
      exact strict _ _ (Fin.le_last j)
  have clear : PhysicalCropNoInput S A := fun i _ j no=>noCol j no i
  have betaRaw (i : Fin 18) (off : i∉S) : β i=0 := by
    rcases omitted i off with atP|atT
    · rw [atP]
      change mat A.transpose b p=0
      rw [P.alignment,diag_apply]
      change ((1:K)-nodes A p)*b p=0
      rw [unit,sub_self,zero_mul]
    · rw [atT,P.lastPhysical]
      exact mat_transpose_last strict b
  have betaPaid : HasBetaOrder 1 11 A β := by
    simpa only [pow_one,β] using betaOrder_of_tap (m:=1) (r:=11) ho (by decide)
  have betaSmall := physical_crop_beta_order S card clear betaRaw betaPaid
  have H : betaSeed A β 1 0=quadraticSeed A b := actual_beta_first_seed_eq_h P.alignment
  have hRaw (i : Fin 18) (off : i∉S) : quadraticSeed A b i=0 := by
    rw [←H]
    have av : mat A.transpose β i=0 := by
      change (∑ j : Fin 18,A j i*β j)=0
      exact Finset.sum_eq_zero fun j _=>by rw [noCol i off j,zero_mul]
    have W0 : reflectedStageWeight A β 0=β := by ext j; simp [reflectedStageWeight]
    simp only [betaSeed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,W0,av,mul_zero,
      reflectedStageWeight,betaRaw i off,zero_mul,sub_self]
  have retainedLabels : weightedSites (reflectedClock (physicalCropMatrix S card A))
      (betaSeed (physicalCropMatrix S card A) (physicalCropColumn S card β) 1 0) =
      weightedSites (reflectedClock A) (quadraticSeed A b) := by
    rw [physical_crop_reflected_clock S card clear,physical_crop_beta_seed S card clear betaRaw,H]
    exact physical_crop_weighted_sites S card _ _ hRaw
  have enough : 5≤(weightedSites (reflectedClock (physicalCropMatrix S card A))
      (betaSeed (physicalCropMatrix S card A) (physicalCropColumn S card β) 1 0)).card := by
    rw [retainedLabels]
    exact D.hSites
  exact beta_one_at_least_five_labels_false (physical_crop_strict S card strict) betaSmall (by decide) enough

#print axioms actual_width_eighteen_dead_raw_column_false
#print axioms actual_minimum_dead_nonterminal_unit_column_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
