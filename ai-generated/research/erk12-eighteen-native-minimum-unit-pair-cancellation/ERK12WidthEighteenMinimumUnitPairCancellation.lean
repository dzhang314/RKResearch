module
public import ERK12WidthEighteenMinimumLivingCensus
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A literal two-live-peer unit fibre with nonzero weighted pure
line has cancelling weights and identical pure reads. The paid
grade-five square, not a signed square inequality, is essential. -/
theorem actual_minimum_visible_two_unit_pair_cancellation
    (ho : HasOrder 12 A b) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (two : (minimumLivingUnit A b).card=2) :
    ∃ j : Fin 18, j<t ∧ b j≠0 ∧ nodes A j=1 ∧
      minimumLivingUnit A b={t,j} ∧ b t+b j=0 ∧
      (∀ u∈zeroSpace A 6,u t=u j) ∧
      (∀ u∈treeSpace A 6,u t=u j) := by
  classical
  obtain ⟨j,jt,jb,jc⟩ := minimum_delayed_visible_unit_has_peer ho F
  have ti : t∈minimumLivingUnit A b :=
    Finset.mem_filter.mpr ⟨mem_physicalLivingSites.mpr last.live,D.terminalUnit⟩
  have ji : j∈minimumLivingUnit A b :=
    Finset.mem_filter.mpr ⟨mem_physicalLivingSites.mpr jb,jc⟩
  have set : minimumLivingUnit A b={t,j} := by
    have inside : ({t,j}:Finset (Fin 18))⊆minimumLivingUnit A b := by
      intro i hi
      obtain rfl|h := Finset.mem_insert.mp hi
      · exact ti
      · rw [Finset.mem_singleton] at h
        rwa [h]
    exact (Finset.eq_of_subset_of_card_le inside (by rw [two]; simp [Ne.symm jt])).symm
  have pairSum (u : Fin 18→K) (pure : u∈zeroSpace A 6)
      (n : ℕ) (pos : n≠0) :
      (∑ i,b i*(u i)^n)=b t*(u t)^n+b j*(u j)^n := by
    have e : (∑ i ∈ ({t,j}:Finset (Fin 18)), b i*(u i)^n)=∑ i,b i*(u i)^n := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ outside
      by_cases live : b i=0
      · rw [live,zero_mul]
      · have off : nodes A i≠1 := by
          intro atOne
          have inU : i∈minimumLivingUnit A b :=
            Finset.mem_filter.mpr ⟨mem_physicalLivingSites.mpr live,atOne⟩
          rw [set] at inU
          exact outside inU
        rw [F.pure_off_unit pure live off,zero_pow pos,mul_zero]
    rw [Finset.sum_insert (by simp [Ne.symm jt]),Finset.sum_singleton] at e
    exact e.symm
  have firstMoment (u : Fin 18→K) (pure : u∈zeroSpace A 6) :
      b t*u t+b j*u j=0 := by
    have e : probe A b 0 u=0 := probe_zeroSpace (k:=0) ho (by decide) pure
    have total : (∑ i,b i*u i)=0 := by
      simpa only [probe,row_apply,dotProduct,pow_zero,mul_one] using e
    have one : (∑ i,b i*u i)=b t*u t+b j*u j := by
      simpa only [pow_one] using pairSum u pure 1 (by decide)
    exact one.symm.trans total
  let L := (zeroSpace A 5).map (diag b)
  have nonbot : L≠⊥ := by
    intro eq
    have x := F.weightedRank
    change finrank K L=1 at x
    rw [eq,finrank_bot] at x
    omega
  obtain ⟨_,⟨u,hu,rfl⟩,weightedNonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonbot
  have marked : diag b u∈L := Submodule.mem_map_of_mem hu
  have ut : u t≠0 := by
    intro zero
    apply weightedNonzero
    apply F.weightedTerminal _ marked
    rw [diag_apply,zero,mul_zero]
  have pu : u∈zeroSpace A 6 := zeroSpace_mono A (by decide) hu
  have linear := firstMoment u pu
  have quadratic : b t*(u t)^2+b j*(u j)^2=0 := by
    have paid : probe A b 0 (u*u)=0 :=
      probe_zeroSpace (k:=0) ho (by decide) (zeroSpace_mul hu hu)
    have ordinary : (∑ i,b i*(u i)^2)=0 := by
      simpa only [probe,row_apply,dotProduct,pow_zero,mul_one,Pi.mul_apply,pow_two] using paid
    exact (pairSum u pu 2 (by decide)).symm.trans ordinary
  have subtract : (b t*u t)*(u t-u j)=0 := by
    linear_combination quadratic - u j * linear
  have eq : u t=u j := sub_eq_zero.mp ((mul_eq_zero.mp subtract).resolve_left
    (mul_ne_zero last.live ut))
  have oppose : b t+b j=0 := by
    have e : (b t+b j)*u t=0 := by
      rw [add_mul]
      simpa only [←eq] using linear
    exact (mul_eq_zero.mp e).resolve_right ut
  have earlier : j<t := lt_of_le_of_ne (not_lt.mp (fun later=>jb (last.after j later))) jt
  have allPure (w : Fin 18→K) (hw : w∈zeroSpace A 6) : w t=w j := by
    have l := firstMoment w hw
    have equal : b t*(w t-w j)=0 := by
      linear_combination l - w j * oppose
    exact sub_eq_zero.mp ((mul_eq_zero.mp equal).resolve_left last.live)
  refine ⟨j,earlier,jb,jc,set,oppose,allPure,?_⟩
  intro w hw
  rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at hw
  obtain ⟨_,⟨a,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  simp only [Pi.add_apply,allPure v hv,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,normTree_clockTree,D.terminalUnit,jc]

#print axioms actual_minimum_visible_two_unit_pair_cancellation

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
