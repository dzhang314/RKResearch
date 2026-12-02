module

public import ERK12WidthEighteenNonalignedClockFibers
public import RKCert.ReviewedNative.WeightedClockBand
public import RKCert.ReviewedNative.ClockHeadFibers

@[expose] public section

/-! # The original cyclic reverse flag has exactly its paid clock marks -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock

noncomputable section
variable {K : Type*} [Field K]

private theorem weightedBand_clock_chain {s : ℕ} (c v : Fin s → K) (n : ℕ) :
    weightedBand c v n = chain (diag c) ⊥ v n := by
  let V := chain (diag c) ⊥ v n
  have bank := (clock_chain_le_iff (T:=diag c) (U:=⊥) (w:=v) n).mp (le_rfl : V≤V)
  apply le_antisymm
  · intro w hw
    obtain ⟨P,d,rfl⟩ := mem_weightedBand.mp hw
    by_cases z : P=0
    · rw [z,map_zero]
      exact V.zero_mem
    have deg := (natDegree_lt_iff_degree_lt z).mpr d
    rw [P.as_sum_range' n deg,map_sum]
    apply V.sum_mem
    intro k hk
    have eq : weightedEval c v (monomial k (P.coeff k)) = P.coeff k • (diag c^k) v := by
      funext i
      simp only [weightedEval_apply,eval_monomial,Pi.smul_apply,smul_eq_mul,
        HeadFiber.clock_power_value,mul_assoc]
    rw [eq]
    exact V.smul_mem _ (bank.2 _ (Finset.mem_range.mp hk))
  · apply (clock_chain_le_iff (T:=diag c) (U:=⊥) (w:=v) n).mpr
    refine ⟨bot_le,?_⟩
    intro k hk
    apply mem_weightedBand.mpr
    refine ⟨X^k,?_ ,?_⟩
    · rw [degree_X_pow]
      exact_mod_cast hk
    · funext i
      simp only [weightedEval_apply,eval_pow,eval_X,HeadFiber.clock_power_value]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At the minimum sextic ranks, actual cyclicity of the first row
and actual escape of the rank-two room pay precisely the first five
reflected clock powers. At least six actual clock values carry it. -/
theorem actual_minimum_nonaligned_cyclic_flags
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    (noEigen : ∀ x : K, diag (reflectedClock A) (firstSeed A b) ≠ x • firstSeed A b)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1) :
    (∀ n ≤ 4, back A b n = weightedBand (reflectedClock A) (firstSeed A b) (n+1)) ∧
    6 ≤ (weightedSites (reflectedClock A) (firstSeed A b)).card := by
  let Y := diag (reflectedClock A)
  let g := firstSeed A b
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have rank6 : WidthTreeRank A 6 = 13 := by
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have rank (n : ℕ) (hn : n ≤ 4) : finrank K (back A b n)=n+1 := by
    rw [(T.measured.flagExact n hn).2.1,first_dim_one nonaligned]
    omega
  have go (n : ℕ) (hn : n < 4) : ¬ (back A b n).map Y ≤ back A b n := by
    obtain rfl|rfl|rfl|rfl : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    · intro inv
      have seed : g∈back A b 0 := Submodule.mem_span_singleton_self _
      have new : Y g∈back A b 0 := inv (Submodule.mem_map_of_mem seed)
      change Y g∈K ∙ g at new
      obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp new
      exact noEigen a h.symm
    · exact escape
    · intro inv
      have inv' : (annih (treeSpace A 8)).map Y ≤ annih (treeSpace A 8) := by rwa [←T.backTwo]
      have gain := actual_reverse_clock_invariant_annihilator_forces_gain
        (A:=A) (b:=b) (j:=7) (r:=2) strict ho (by decide) (by decide) inv'
      change WidthTreeRank A 7+2≤WidthTreeRank A 8 at gain
      rw [T.rankSeven,T.rankEight] at gain
      omega
    · intro inv
      have inv' : (annih (treeSpace A 7)).map Y ≤ annih (treeSpace A 7) := by rwa [←T.backThree]
      have gain := actual_reverse_clock_invariant_annihilator_forces_gain
        (A:=A) (b:=b) (j:=6) (r:=2) strict ho (by decide) (by decide) inv'
      change WidthTreeRank A 6+2≤WidthTreeRank A 7 at gain
      rw [rank6,T.rankSeven] at gain
      omega
  have step (n : ℕ) (hn : n < 4) :
      back A b (n+1) = back A b n ⊔ (back A b n).map Y := by
    let V := back A b n
    have inc : V⊔V.map Y ≤ back A b (n+1) :=
      sup_le (adjointFlag_le_succ _ _) (adjointFlag_clock _ _)
    have growth : V < V⊔V.map Y :=
      lt_of_le_of_ne le_sup_left (fun e=>go n hn (le_sup_right.trans e.ge))
    have gt := Submodule.finrank_lt_finrank_of_lt growth
    have old := rank n (by omega)
    have new := rank (n+1) (by omega)
    change finrank K V < finrank K ↥(V⊔V.map Y) at gt
    change finrank K V=n+1 at old
    exact (Submodule.eq_of_le_of_finrank_le inc (by omega)).symm
  have shape (n : ℕ) (hn : n ≤ 4) : back A b n = chain Y ⊥ g (n+1) := by
    induction n with
    | zero =>
      change K ∙ g = chain Y ⊥ g 1
      simp only [chain,pow_zero,one_apply_eq_self,bot_sup_eq]
    | succ n ih =>
      rw [step n (by omega),ih (by omega)]
      exact clock_chain_next (by simp) (by omega)
  have band (n : ℕ) (hn : n ≤ 4) :
      back A b n = weightedBand (reflectedClock A) g (n+1) := by
    rw [weightedBand_clock_chain]
    exact shape n hn
  refine ⟨band,?_⟩
  by_contra! short
  change (weightedSites (reflectedClock A) g).card < 6 at short
  have eqR : annih (treeSpace A 6) = (weightedEval (reflectedClock A) g).range := by
    rw [←T.measured.backFull,band 4 (by decide),weightedBand_eq_range]
    omega
  apply actual_minimum_E6_annihilator_not_clock_invariant strict ho f6
  rw [eqR]
  rintro _ ⟨v,hv,rfl⟩
  exact weighted_range_clock _ _ hv

/-- A zero original first residual coefficient is an actual original
coordinate axis in the numerical sixth tree space in the cyclic case. -/
theorem actual_minimum_cyclic_seed_null_axis
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) (nonaligned : firstSeed A b ≠ 0)
    (noEigen : ∀ x : K, diag (reflectedClock A) (firstSeed A b) ≠ x • firstSeed A b)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1)
    {i : Fin 18} (quiet : firstSeed A b i = 0) :
    coordinate (K:=K) i ∈ treeSpace A 6 := by
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have band := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).1
  apply coordinate_mem_of_annih_zero (treeSpace A 6) i
  intro w hw
  rw [←T.measured.backFull,band 4 (by decide)] at hw
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hw
  simp [weightedEval_apply,quiet]

#print axioms actual_minimum_nonaligned_cyclic_flags
#print axioms actual_minimum_cyclic_seed_null_axis

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
