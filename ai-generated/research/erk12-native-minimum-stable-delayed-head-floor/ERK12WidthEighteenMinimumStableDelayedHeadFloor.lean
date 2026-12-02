module

public import ERK12WidthEighteenMinimumDelayedLivingFibre
public import ERK12WidthEighteenJointFibreKernel
public import ERK12ProtectedClockPools

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Stable delayed length-two head and short pure-support tests -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem stable_delayed_head_to_weighted_band {s n : ℕ} (c a w : Fin s → K)
    (U : Submodule K (Fin s → K)) (raw : U ≤ ghostSpace a) :
    (chain (diag c) U w n).map (diag a) ≤ weightedBand c (diag a w) n := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨u,hu,P,degree,rfl⟩ := HeadFiber.exists_poly hv
  refine mem_weightedBand.mpr ⟨P,degree,?_⟩
  ext i
  have z := mem_ghostSpace.mp (raw hu) i
  simp only [weightedEval_apply,diag_apply,Pi.add_apply,mul_add,z,zero_add]
  ring

private theorem stable_delayed_head_first_eight_moments (ho : HasOrder 12 A b)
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

private theorem stable_delayed_active_weighted_pool_sites_le {s : ℕ} (b c w : Fin s → K) :
    allPoolSites b c w ⊆ weightedSites c (diag b w) := by
  intro a ha
  obtain ⟨i,ci,tap⟩ := clockPool_live_witness (Finset.mem_filter.mp ha).2
  exact mem_weightedSites.mpr ⟨i,tap,ci⟩

omit [CharZero K] in
private theorem stable_delayed_active_square_weighted_sites_subset {s : ℕ} (b c w : Fin s → K) :
    weightedSites c (diag b (w*w)) ⊆ weightedSites c (diag b w) := by
  intro a ha
  obtain ⟨i,tap,ci⟩ := mem_weightedSites.mp ha
  change b i*(w i*w i)≠0 at tap
  exact mem_weightedSites.mpr ⟨i,mul_ne_zero (mul_ne_zero_iff.mp tap).1
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp tap).2).1,ci⟩

omit [CharZero K] in
private theorem stable_delayed_square_shift (w : Fin 18→K) (k : ℕ) :
    clockMoment b (nodes A) (w*w) (k+2)=
      clockMoment b (nodes A) (diag (nodes A) w*diag (nodes A) w) k := by
  simp only [clockMoment,row_apply,dotProduct,Pi.mul_apply,diag_apply,pow_add]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [CharZero K] in
private theorem stable_delayed_square_two_moments (ho : HasOrder 12 A b)
    {w : Fin 18→K} (w5 : w∈zeroSpace A 5) :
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

/-- Four exact original second head moments. The higher two are
paid by putting a single clock into each of the two quintic inputs,
not by assigning a smaller pure grade to their product. -/
theorem actual_minimum_stable_delayed_head_square_moments
    (ho : HasOrder 12 A b) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A 2 U w) :
    ∀ k<4,clockMoment b (nodes A) (w*w) k=0 := by
  have p := (clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) 2).mp H.five.ge
  have w5 : w∈zeroSpace A 5 := by
    have z := p.2 0 (by decide)
    rw [pow_zero] at z
    exact z
  have cw5 : diag (nodes A) w∈zeroSpace A 5 := by simpa only [pow_one] using p.2 1 (by decide)
  intro k small
  by_cases early : k<2
  · exact stable_delayed_square_two_moments ho w5 k early
  · have order : k=(k-2)+2 := by omega
    rw [order,stable_delayed_square_shift]
    exact stable_delayed_square_two_moments ho cw5 (k-2) (by omega)

/-- An original delayed length-two raw core has five active living
head labels; this uses no origin debit or unit uniqueness. If there
were at most four, the two pools both vanish. Any nonunit label
then requires equal amplitudes at two distinct physical living rows. -/
theorem actual_minimum_stable_delayed_head_clock_floor
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    (k6 : WidthGhostRank A b 6=3) {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A 2 U w) (raw : U≤ghostSpace b) :
    5≤(weightedSites (nodes A) (diag b w)).card := by
  let c := nodes A
  let S := weightedSites c (diag b w)
  have atLeast : 3 ≤ S.card := by
    have eq := weighted_image_add_ghost_rank b (zeroSpace A 6)
    change finrank K ((zeroSpace A 6).map (diag b)) +
      WidthGhostRank A b 6 = WidthPureRank A 6 at eq
    rw [f6,k6,H.six] at eq
    have rank : finrank K ((chain (diag c) U w 3).map (diag b)) = 3 := by
      change finrank K ((chain (diag c) U w 3).map (diag b))+3=6 at eq
      omega
    have e := Submodule.finrank_mono (stable_delayed_head_to_weighted_band c b w U raw (n:=3))
    rw [rank,weightedBand_rank_min] at e
    exact e.trans (min_le_right _ _)
  change 5≤S.card
  by_contra! small
  have firstPool := clock_pools_zero_of_moments b c w 8
    ((Finset.card_le_card (stable_delayed_active_weighted_pool_sites_le b c w)).trans (by omega : S.card≤8))
    (stable_delayed_head_first_eight_moments ho H)
  have secondPool := clock_pools_zero_of_moments b c (w*w) 4
    ((Finset.card_le_card ((stable_delayed_active_weighted_pool_sites_le b c (w*w)).trans
      (stable_delayed_active_square_weighted_sites_subset b c w))).trans (by omega : S.card≤4))
    (actual_minimum_stable_delayed_head_square_moments ho H)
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
      ho D H raw a1 ji.symm i0 j0 ci cj k bk ck with h|h
    · exact ki h
    · exact kj h
  have b1 := firstPool a
  rw [clock_pool_of_two ji.symm ci cj (fun k ki kj ck=>by rw [other k ki kj ck,zero_mul])] at b1
  have b2 := secondPool a
  rw [clock_pool_of_two ji.symm ci cj (fun k ki kj ck=>by rw [other k ki kj ck,zero_mul])] at b2
  change b i*(w i*w i)+b j*(w j*w j)=0 at b2
  have d : (b j*w j)*(w j-w i)=0 := by linear_combination b2-w i*b1
  have equal : w j=w i := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left bj)
  exact ji (actual_minimum_delayed_nonunit_living_amplitude_inj ho D H raw a1 j0 i0 cj ci equal)

/-- A true grade-six pure with at most two live numerical labels
in its original support has zero ordinary image, provided the
actual length-two head covers at least five labels. -/
theorem minimum_stable_delayed_pure_two_living_labels_raw
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A 2 U w) (raw : U≤ghostSpace b)
    (many : 5≤(weightedSites (nodes A) (diag b w)).card)
    {v : Fin 18→K} (pure : v∈zeroSpace A 6)
    (two : ((activeProduct b v).image (nodes A)).card≤2) : v∈ghostSpace b := by
  have inW : diag b v∈weightedBand (nodes A) (diag b w) 3 := by
    rw [H.six] at pure
    exact stable_delayed_head_to_weighted_band (nodes A) b w U raw (Submodule.mem_map_of_mem pure)
  obtain ⟨Q,deg,eq⟩ := mem_weightedBand.mp inW
  let L := (activeProduct b v).image (nodes A)
  let T := weightedSites (nodes A) (diag b w)
  have cardD : 3≤(T \ L).card := by
    have sh := Finset.card_le_card_sdiff_add_card (s:=T) (t:=L)
    change 5≤T.card at many
    change L.card≤2 at two
    omega
  have roots (z : K) (hz : z∈T \ L) : Q.eval z=0 := by
    obtain ⟨active,off⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨i,inI,ci⟩ := mem_weightedSites.mp active
    have zero : b i*v i=0 := by
      by_contra nonzero
      exact off (Finset.mem_image.mpr ⟨i,mem_activeProduct.mpr nonzero,ci⟩)
    have z0 := congrFun eq i
    rw [weightedEval_apply,ci,diag_apply b v,zero] at z0
    exact (mul_eq_zero.mp z0).resolve_right inI
  have q0 : Q=0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero _
    (deg.trans_le (WithBot.coe_le_coe.mpr cardD)) roots
  exact mem_ghostSpace.mpr (fun i=>by
    have read := congrFun eq i
    rw [q0,map_zero,Pi.zero_apply] at read
    exact read.symm)

/-- Actual F6, five supported physical positions: paid ordinary
pool detection and physical donor counting leave at most two
living numerical labels. Thus every such pure column is raw. -/
theorem minimum_stable_delayed_pure_five_support_raw
    (ho : HasOrder 12 A b) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (H : MinimumLiveHead A 2 U w) (raw : U≤ghostSpace b)
    (many : 5≤(weightedSites (nodes A) (diag b w)).card)
    {v : Fin 18→K} (pure : v∈zeroSpace A 6)
    {S : Finset (Fin 18)} (five : S.card≤5) (support : ∀ i∉S,v i=0) : v∈ghostSpace b := by
  have cover := (Finset.card_le_card (allPoolSites_subset_slots (b:=b) (c:=nodes A) support)).trans
    Finset.card_image_le
  have zero := clock_pools_zero_of_moments b (nodes A) v 5 (cover.trans five) (by
    intro k paid
    have eq : clockMoment b (nodes A) v k=probe A b k v := by
      simp only [clockMoment,probe,row_apply,dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [eq]
    exact probe_zeroSpace (j:=6) (k:=k) ho (by omega) pure)
  have count := balanced_touched_clock_count b (nodes A) v zero
  have sub : activeProduct b v⊆S := by
    intro i hi
    by_contra off
    exact (mul_ne_zero_iff.mp (mem_activeProduct.mp hi)).2 (support i off)
  have cap := (Finset.card_le_card sub).trans five
  exact minimum_stable_delayed_pure_two_living_labels_raw H raw many pure (by omega)

#print axioms actual_minimum_stable_delayed_head_square_moments
#print axioms actual_minimum_stable_delayed_head_clock_floor
#print axioms minimum_stable_delayed_pure_two_living_labels_raw
#print axioms minimum_stable_delayed_pure_five_support_raw

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
