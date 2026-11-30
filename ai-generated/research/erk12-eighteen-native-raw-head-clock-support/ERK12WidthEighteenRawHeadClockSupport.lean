module
public import ERK12WidthEighteenCoreFreeCompletionPayment
public import ERK12WidthEighteenAllRawCensus
public import ERK12WidthEighteenQZeroRawOpening
public import RKCert.ReviewedNative.ReverseFlag
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section

private theorem chain_le_of_head_inside {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (G : Submodule K V) (w : V)
    (stable : G.map T≤G) (inside : w∈G) (n : ℕ) :
    chain T G w n≤G := by
  have powers (k : ℕ) : (T^k) w∈G := by
    induction k with
    | zero => simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply] using inside
    | succ k ih =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
      exact stable (Submodule.mem_map_of_mem ih)
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact sup_le ih ((Submodule.span_singleton_le_iff_mem _ _).mpr (powers n))

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem degree_reflected_power_le (k : ℕ) :
    (((1:K[X])-X)^k).natDegree≤k := by
  have base : ((1:K[X])-X).natDegree≤1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  simpa only [Nat.mul_one] using (natDegree_pow_le_of_le k base)

private theorem degree_clock_power_le (j : ℕ) : ((X:K[X])^j).natDegree≤j := by
  simpa only [Nat.mul_one] using (natDegree_pow_le_of_le j
    (show (X:K[X]).natDegree≤1 from natDegree_X_le))

/-- Exact reflected h clock powers use the original paid reverse flags. -/
private theorem literal_h_marks_in_back (j : ℕ) :
    ((diag (reflectedClock A))^j) (quadraticSeed A b)∈back A b (1+j) := by
  induction j with
  | zero =>
    simp only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply,Nat.add_zero]
    exact adjointFlag_credit (pairCredit A b) 0 (Submodule.mem_span_singleton_self _)
  | succ j ih =>
    rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
    exact adjointFlag_clock (pairCredit A b) (1+j) (Submodule.mem_map_of_mem ih)

private theorem literal_h_mark_eq_q (j : ℕ) :
    weightedEval (reflectedClock A) (quadraticSeed A b) ((X:K[X])^j)=
      ((diag (reflectedClock A))^j) (quadraticSeed A b) := by
  funext i
  rw [weightedEval_apply,eval_pow,eval_X,diag,LinearMap.pow_mulLeft]
  rfl

/-- A true h-read pays four additional reflected powers on every
one of the r genuine grade-five head marks. The resulting exact
separate weighted pool moments include the constant test. -/
theorem actual_raw_head_h_clock_moments
    (ho : HasOrder 12 A b) {r : ℕ} (pos : 0<r) {w : Fin 18 → K}
    (head : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r) :
    ∀ e<r+4,clockMoment (quadraticSeed A b) (reflectedClock A) w e=0 := by
  intro e lim
  let k := min (r-1) e
  let j := e-k
  have ke : k≤e := Nat.min_le_right _ _
  have kr : k<r := (Nat.min_le_left _ _).trans_lt (by omega)
  have kj : k+j=e := by dsimp only [j]; omega
  have j4 : j≤4 := by
    by_cases e0 : e≤r-1
    · simp only [j,k,Nat.min_eq_right e0,Nat.sub_self,Nat.zero_le]
    · simp only [j,k,Nat.min_eq_left (show r-1≤e by omega)]
      omega
  let P := ((1:K[X])-X)^k
  let Q := (X:K[X])^j
  have pd : P.degree < (r:WithBot ℕ) :=
    degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr ((degree_reflected_power_le (K:=K) k).trans_lt kr))
  have primal := actual_quintic_head_polynomial_mem head P pd
  have backQ : weightedEval (reflectedClock A) (quadraticSeed A b) Q ∈ back A b (1+j) := by
    rw [show Q=(X:K[X])^j from rfl,literal_h_mark_eq_q]
    exact literal_h_marks_in_back j
  have pay := mem_annih.mp (back_annih ho 5 (1+j) (by omega) backQ) _
    (zeroSpace_le_treeSpace A 5 primal)
  calc
    _ = row (weightedEval (reflectedClock A) (quadraticSeed A b) Q)
        (weightedEval (nodes A) w P) := by
      simp only [clockMoment,row_apply,dotProduct,weightedEval_apply,P,Q,
        eval_pow,eval_X,eval_sub,eval_one]
      apply Finset.sum_congr rfl
      intro i _
      change quadraticSeed A b i*((reflectedClock A i)^e*w i)=
        ((reflectedClock A i)^j*quadraticSeed A b i)*((reflectedClock A i)^k*w i)
      rw [←kj,pow_add]
      ring
    _=0 := pay

/-- In the true all-raw head chart, r+5 distinct raw clocks must
carry nonzero pooled hw. No terminal numerator assumption. -/
theorem actual_all_raw_head_has_many_nonzero_pools
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {r : ℕ} (pos : 0<r) {w : Fin 18 → K}
    (head : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5) :
    r+5≤(allPoolSites (quadraticSeed A b) (reflectedClock A) w).card := by
  let G := sharpRawAnchoredBalanced A b
  have wF : w∈zeroSpace A 5 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [head]
    exact actual_chain_head_mem (diag (nodes A)) G w k
  have raw := allRaw wF
  have anc := origin_zeroSpace strict 5 wF
  by_contra few
  have cap : (allPoolSites (quadraticSeed A b) (reflectedClock A) w).card≤r+4 := by omega
  have z := clock_pools_zero_of_moments _ _ _ (r+4) cap
    (actual_raw_head_h_clock_moments ho pos head)
  have core : w∈G := mem_sharpRawAnchoredBalanced.mpr ⟨⟨raw,anc⟩,z⟩
  have stable : G.map (diag (nodes A))≤G := sharp_raw_anchored_balanced_clock_invariant
  have full : zeroSpace A 5≤G := by
    rw [head]
    exact chain_le_of_head_inside _ G _ stable core r
  have le := Submodule.finrank_mono full
  change WidthPureRank A 5≤finrank K (sharpRawAnchoredBalanced A b) at le
  rw [actual_width18_quintic_pure_rank_five strict ho] at le
  omega

/-- At maximal head length every actual raw stage has a nonzero
hw read and the ten raw numerical clocks are pairwise distinct. -/
theorem actual_all_raw_penta_head_saturates_raw_clocks
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {w : Fin 18 → K}
    (head : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 5)
    (rank : finrank K (sharpRawAnchoredBalanced A b)+5=5) :
    Set.InjOn (reflectedClock A) (physicalZeroSites b : Set (Fin 18)) ∧
      ∀ i : Fin 18,b i=0 → quadraticSeed A b i*w i≠0 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  let V := physicalZeroSites b
  let S := V.filter (fun i=>h i*w i≠0)
  have raw : w∈ghostSpace b := allRaw (by
    rw [head]
    exact actual_chain_head_mem (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 4)
  have tenV : V.card=10 := (actual_sharp_all_raw_census strict ho f6 allRaw).1
  have tenPools : 10≤(allPoolSites h y w).card :=
    actual_all_raw_head_has_many_nonzero_pools strict ho allRaw (by decide : 0<5) head rank
  have into : allPoolSites h y w⊆S.image y := by
    intro z hz
    obtain ⟨i,clock,prod⟩ := clockPool_live_witness (Finset.mem_filter.mp hz).2
    have br := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_right
      (mul_ne_zero_iff.mp prod).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_physicalZeroSites.mpr br,prod⟩,clock⟩
  have middle : 10≤(S.image y).card := tenPools.trans (Finset.card_le_card into)
  have below : S.card≤10 := (Finset.card_filter_le _ _).trans_eq tenV
  have same : S=V := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by rw [tenV]; exact middle.trans Finset.card_image_le)
  have img : (S.image y).card=S.card := le_antisymm Finset.card_image_le (below.trans middle)
  refine ⟨?_,fun i ri=>?_⟩
  · have inj := Finset.card_image_iff.mp img
    rw [same] at inj
    exact inj
  · have mem : i∈S := by rw [same]; exact mem_physicalZeroSites.mpr ri
    exact (Finset.mem_filter.mp mem).2

#print axioms actual_raw_head_h_clock_moments
#print axioms actual_all_raw_head_has_many_nonzero_pools
#print axioms actual_all_raw_penta_head_saturates_raw_clocks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
