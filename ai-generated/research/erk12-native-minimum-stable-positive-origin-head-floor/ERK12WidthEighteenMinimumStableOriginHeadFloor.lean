module

public import ERK12WidthEighteenMinimumStableOriginFrame
public import ERK12WidthEighteenMinimumDelayedLivingFibre
public import ERK12WidthEighteenJointFibreKernel
public import ERK12ProtectedClockPools

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Genuine positive-origin stable small-support pure reads -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem stable_origin_head_to_weighted_band {s n : ℕ} (c a w : Fin s → K)
    (U : Submodule K (Fin s → K)) (raw : U ≤ ghostSpace a) :
    (chain (diag c) U w n).map (diag a) ≤ weightedBand c (diag a w) n := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨u,hu,P,degree,rfl⟩ := HeadFiber.exists_poly hv
  refine mem_weightedBand.mpr ⟨P,degree,?_⟩
  ext i
  have z := mem_ghostSpace.mp (raw hu) i
  simp only [weightedEval_apply,diag_apply,Pi.add_apply,mul_add,z,zero_add]
  ring

private theorem stable_origin_head_first_eight_moments (ho : HasOrder 12 A b)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K} (H : MinimumLiveHead A 2 U w) :
    ∀ k < 8, clockMoment b (nodes A) w k = 0 := by
  have chain := (clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) 2).mp H.five.ge
  -- The selected powers are actual members of F5, not new arbitrary polynomials.
  have w5 : w ∈ zeroSpace A 5 := by
    have paid := chain.2 0 (by decide)
    rw [pow_zero] at paid
    exact paid
  have cw5 : diag (nodes A) w ∈ zeroSpace A 5 := by
    simpa only [pow_one] using chain.2 1 (by decide)
  have probe_eq (z : Fin 18 → K) (k : ℕ) : clockMoment b (nodes A) z k = probe A b k z := by
    simp only [clockMoment,probe,row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  intro k small
  by_cases le6 : k ≤ 6
  · rw [probe_eq]
    exact probe_zeroSpace ho (by omega) w5
  · have e : k = 6 + 1 := by omega
    rw [e]
    calc
      _ = clockMoment b (nodes A) (diag (nodes A) w) 6 := by
        simp only [clockMoment,row_apply,dotProduct,diag_apply,pow_succ]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = probe A b 6 (diag (nodes A) w) := probe_eq _ _
      _ = 0 := probe_zeroSpace ho (by decide) cw5

private theorem stable_origin_second_two_moments (ho : HasOrder 12 A b)
    {w : Fin 18 → K} (w5 : w∈zeroSpace A 5) :
    ∀ k<2,clockMoment b (nodes A) (w*w) k=0 := by
  intro k paid
  have w10 : w*w∈zeroSpace A (5+5) := zeroSpace_mul (m:=5) (n:=5) w5 w5
  have eq : clockMoment b (nodes A) (w*w) k=probe A b k (w*w) := by
    simp only [clockMoment,probe,row_apply,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq]
  exact probe_zeroSpace (j:=5+5) (k:=k) ho (by omega) w10

private theorem stable_origin_square_unit_pool
    {t : Fin 18} (last : LastActive b t)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (F : MinimumStableOriginFrame A b t U w) :
    clockCharge b (nodes A) (w*w) 1 = w t*clockCharge b (nodes A) w 1 := by
  simp only [clockCharge,row_apply,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases unit : nodes A i=1
  · by_cases live : b i=0
    · simp [live]
    · simp only [clockPart,unit,ite_true,Pi.mul_apply]
      rw [minimum_stable_origin_unit_amplitudes F last live unit]
      ring
  · simp [clockPart,unit]

private theorem active_weighted_pool_sites_le {s : ℕ} (b c w : Fin s → K) :
    allPoolSites b c w ⊆ weightedSites c (diag b w) := by
  intro a ha
  obtain ⟨i,ci,tap⟩ := clockPool_live_witness (Finset.mem_filter.mp ha).2
  exact mem_weightedSites.mpr ⟨i,tap,ci⟩

omit [CharZero K] in
private theorem active_square_weighted_sites_subset {s : ℕ} (b c w : Fin s → K) :
    weightedSites c (diag b (w*w)) ⊆ weightedSites c (diag b w) := by
  intro a ha
  obtain ⟨i,tap,ci⟩ := mem_weightedSites.mp ha
  change b i*(w i*w i)≠0 at tap
  exact mem_weightedSites.mpr ⟨i,mul_ne_zero (mul_ne_zero_iff.mp tap).1
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp tap).2).1,ci⟩

/-- The actual positive-origin head uses at least nine physical
living labels, without assuming a unique living unit row. At ≤8
labels the first pools vanish; the nonunit head sites then must
be roots of its quadratic model multiplier. The unit second
pool is already zero, and the remaining two are detected by the
two paid second moments. This would require an
equal-amplitude pair at a nonunit clock, which is prohibited. -/
theorem actual_minimum_stable_positive_origin_head_clock_floor
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    (k6 : WidthGhostRank A b 6=3) {t : Fin 18} (last : LastActive b t)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (F : MinimumStableOriginFrame A b t U w) :
    9 ≤ (weightedSites (nodes A) (diag b w)).card := by
  let c := nodes A
  let S := weightedSites c (diag b w)
  have atLeast : 3 ≤ S.card := by
    have eq := weighted_image_add_ghost_rank b (zeroSpace A 6)
    change finrank K ((zeroSpace A 6).map (diag b)) +
      WidthGhostRank A b 6 = WidthPureRank A 6 at eq
    rw [f6,k6,F.head.six] at eq
    have rank : finrank K ((chain (diag c) U w 3).map (diag b)) = 3 := by
      change finrank K ((chain (diag c) U w 3).map (diag b))+3=6 at eq
      omega
    have e := Submodule.finrank_mono (stable_origin_head_to_weighted_band c b w U F.core (n:=3))
    rw [rank,weightedBand_rank_min] at e
    exact e.trans (min_le_right _ _)
  change 9≤S.card
  by_contra! small
  have firstPool := clock_pools_zero_of_moments b c w 8
    ((Finset.card_le_card (active_weighted_pool_sites_le b c w)).trans (by omega : S.card≤8))
    (stable_origin_head_first_eight_moments ho F.head)
  obtain ⟨Q,dQ,each⟩ := F.model
  have QN : Q≠0 := by
    intro z
    have a := each t last.live
    rw [F.delayed.terminalUnit,z,eval_zero,zero_mul,add_zero,minimum_legendre_six_eval] at a
    norm_num at a
  have roots (a : K) (sa : a∈S.erase 1) : Q.eval a=0 := by
    obtain ⟨an,atSite⟩ := Finset.mem_erase.mp sa
    obtain ⟨i,bi,ci⟩ := mem_weightedSites.mp atSite
    obtain ⟨j,ji,cj,bj⟩ := zero_clock_pool_has_other (firstPool a) ci bi
    have i0 := (mul_ne_zero_iff.mp bi).1
    have j0 := (mul_ne_zero_iff.mp bj).1
    by_contra no
    have e := each i i0
    have f := each j j0
    change nodes A i=a at ci
    change nodes A j=a at cj
    rw [ci] at e
    rw [cj] at f
    have amp : w i=w j := mul_left_cancel₀ no (add_left_cancel (e.trans f.symm))
    exact ji (actual_minimum_delayed_nonunit_living_amplitude_inj
      ho F.delayed F.head F.core an i0 j0 ci cj amp).symm
  have rms : (S.erase 1).card≤2 := by
    by_contra! too
    exact QN (eq_zero_of_degree_lt_of_eval_finset_eq_zero _
      (dQ.trans_le (WithBot.coe_le_coe.mpr (by omega : 3≤(S.erase 1).card))) roots)
  have sqUnit : clockCharge b c (w*w) 1=0 := by
    change clockCharge b (nodes A) (w*w) 1=0
    rw [stable_origin_square_unit_pool last F]
    change w t*clockCharge b c w 1=0
    rw [firstPool 1,mul_zero]
  have squareCover : allPoolSites b c (w*w)⊆S.erase 1 := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_,?_⟩
    · intro e
      subst a
      exact (Finset.mem_filter.mp ha).2 sqUnit
    · exact active_square_weighted_sites_subset b c w
        (active_weighted_pool_sites_le b c (w*w) ha)
  have two : (allPoolSites b c (w*w)).card≤2 :=
    (Finset.card_le_card squareCover).trans rms
  have secondPool := clock_pools_zero_of_moments b c (w*w) 2 two
    (stable_origin_second_two_moments ho F.quintic)
  have available : (S.erase 1).Nonempty := by
    apply Finset.card_pos.mp
    by_cases one : (1:K)∈S
    · rw [Finset.card_erase_of_mem one]
      omega
    · rw [Finset.erase_eq_of_notMem one]
      omega
  obtain ⟨a,sa⟩ := available
  obtain ⟨a1,atSite⟩ := Finset.mem_erase.mp sa
  obtain ⟨i,bi,ci⟩ := mem_weightedSites.mp atSite
  obtain ⟨j,ji,cj,bj⟩ := zero_clock_pool_has_other (firstPool a) ci bi
  have i0 := (mul_ne_zero_iff.mp bi).1
  have j0 := (mul_ne_zero_iff.mp bj).1
  have other (k : Fin 18) (ki : k≠i) (kj : k≠j) (ck : c k=a) : b k=0 := by
    by_contra bk
    rcases actual_minimum_delayed_nonunit_living_two_exhaust
      ho F.delayed F.head F.core a1 ji.symm i0 j0 ci cj k bk ck with h|h
    · exact ki h
    · exact kj h
  have b1 := firstPool a
  rw [clock_pool_of_two ji.symm ci cj (fun k ki kj ck=>by rw [other k ki kj ck,zero_mul])] at b1
  have b2 := secondPool a
  rw [clock_pool_of_two ji.symm ci cj (fun k ki kj ck=>by rw [other k ki kj ck,zero_mul])] at b2
  change b i*(w i*w i)+b j*(w j*w j)=0 at b2
  have d : (b j*w j)*(w j-w i)=0 := by
    linear_combination b2-w i*b1
  have equal : w j=w i := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left bj)
  exact ji (actual_minimum_delayed_nonunit_living_amplitude_inj
    ho F.delayed F.head F.core a1 j0 i0 cj ci equal)

/-- Any original pure sextic on six physical sites or fewer is
raw in the positive-origin chart, including across the unit fibre. -/
theorem actual_minimum_stable_positive_origin_small_pure_support_raw
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    (k6 : WidthGhostRank A b 6=3) {t : Fin 18} (last : LastActive b t)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (F : MinimumStableOriginFrame A b t U w)
    {v : Fin 18 → K} (pure : v ∈ zeroSpace A 6) {S : Finset (Fin 18)}
    (size : S.card ≤ 6) (support : ∀ i ∉ S, v i=0) :
    v∈ghostSpace b := by
  have many := actual_minimum_stable_positive_origin_head_clock_floor ho f6 k6 last F
  have inW : diag b v ∈ weightedBand (nodes A) (diag b w) 3 := by
    rw [F.head.six] at pure
    exact stable_origin_head_to_weighted_band (nodes A) b w U F.core (Submodule.mem_map_of_mem pure)
  obtain ⟨Q,deg,eq⟩ := mem_weightedBand.mp inW
  let L := S.image (nodes A)
  let T := weightedSites (nodes A) (diag b w)
  have cardL : L.card≤6 := Finset.card_image_le.trans size
  have cardD : 3≤(T \ L).card := by
    have sh := Finset.card_le_card_sdiff_add_card (s:=T) (t:=L)
    change 9≤T.card at many
    omega
  have roots (z : K) (hz : z∈T \ L) : Q.eval z=0 := by
    obtain ⟨active,off⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨i,inI,ci⟩ := mem_weightedSites.mp active
    have notI : i∉S := fun iS=>off (Finset.mem_image.mpr ⟨i,iS,ci⟩)
    have z0 := congrFun eq i
    rw [weightedEval_apply,ci,diag_apply b v,support i notI,mul_zero] at z0
    exact (mul_eq_zero.mp z0).resolve_right inI
  have q0 : Q=0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero _
    (deg.trans_le (WithBot.coe_le_coe.mpr cardD)) roots
  exact mem_ghostSpace.mpr (fun i=>by
    have read := congrFun eq i
    rw [q0,map_zero,Pi.zero_apply] at read
    exact read.symm)

#print axioms actual_minimum_stable_positive_origin_head_clock_floor
#print axioms actual_minimum_stable_positive_origin_small_pure_support_raw

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
