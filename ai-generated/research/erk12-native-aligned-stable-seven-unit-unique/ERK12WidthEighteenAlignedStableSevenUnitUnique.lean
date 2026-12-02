module

public import ERK12WidthEighteenAlignedStableSevenExactMasks
public import ERK12WidthEighteenMinimumInvariantAnnihilator

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The unit terminal in the actual stable seven-zero aligned chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem map_clock_head_le_weighted_band {s n : ℕ} (c a w : Fin s → K)
    (U : Submodule K (Fin s → K)) (raw : U ≤ ghostSpace a) :
    (chain (diag c) U w n).map (diag a) ≤ weightedBand c (diag a w) n := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨u,hu,P,degree,rfl⟩ := HeadFiber.exists_poly hv
  refine mem_weightedBand.mpr ⟨P,degree,?_⟩
  ext i
  have z := mem_ghostSpace.mp (raw hu) i
  simp only [weightedEval_apply,diag_apply,Pi.add_apply,mul_add,z,zero_add]
  ring

/-- The stable seven-zero chart cannot have a second **living**
row at the unit abscissa. Zero-weight unit-clock rows are allowed. -/
theorem actual_minimum_stable_seven_living_unit_unique
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (live : b t ≠ 0)
    (unit : nodes A t = 1)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7) :
    ∀ i, b i ≠ 0 → nodes A i = 1 → i = t := by
  obtain ⟨_,_,_,weightedKernel,v,vRaw,_,_,vPure⟩ :=
    actual_minimum_stable_seven_saturated_origin strict ho f6 same seven
  obtain ⟨r,U,w,H⟩ := actual_minimum_live_head strict ho f6
  obtain ⟨three,rankTwo⟩ :=
    (actual_minimum_stable_raw_high_census strict ho f6 same).2.2 (by omega)
  obtain ⟨r2,uEq⟩ := rankTwo H
  subst r
  have uRaw : U ≤ ghostSpace b := by rw [uEq]; exact inf_le_right
  have all : ∀ i, b i ≠ 0 → nodes A i = 1 → w i = w t := by
    rw [H.six] at vPure
    obtain ⟨g,gU,Q,_,decomp⟩ := HeadFiber.exists_poly vPure
    have L1 : (minimumLegendreSix K).eval 1 = 1 := by
      rw [minimum_legendre_six_eval]
      norm_num
    have pair (i) (bi : b i ≠ 0) (ci : nodes A i = 1) : w i * Q.eval 1 = -1 := by
      have v0 : v i = 0 := (mul_eq_zero.mp (mem_ghostSpace.mp vRaw i)).resolve_left bi
      have g0 : g i = 0 := (mul_eq_zero.mp (mem_ghostSpace.mp (uRaw gU) i)).resolve_left bi
      have point := congrFun decomp i
      rw [mul_comm]
      simpa only [Pi.sub_apply,Pi.add_apply,evalNodes_apply,weightedEval_apply,ci,L1,
        v0,g0,zero_sub,zero_add] using point.symm
    have qN : Q.eval 1 ≠ 0 := by
      intro qz
      have e := pair t live unit
      rw [qz,mul_zero] at e
      exact (neg_ne_zero.mpr one_ne_zero) e.symm
    intro i bi ci
    apply mul_right_cancel₀ qN
    rw [pair i bi ci,pair t live unit]
  have sites : 3 ≤ (weightedSites (nodes A) (diag b w)).card := by
    have pay := weighted_image_add_ghost_rank b (zeroSpace A 6)
    change finrank K ((zeroSpace A 6).map (diag b)) +
      WidthGhostRank A b 6 = WidthPureRank A 6 at pay
    have six : WidthGhostRank A b 6 = 3 := by
      change finrank K (zeroSpace A 6 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) = 3
      rw [←same]
      exact three
    rw [six,f6,H.six] at pay
    have spanRank : finrank K ((chain (diag (nodes A)) U w 3).map (diag b)) = 3 := by
      change finrank K ((chain (diag (nodes A)) U w 3).map (diag b)) + 3 = 6 at pay
      omega
    have rank := Submodule.finrank_mono (map_clock_head_le_weighted_band (nodes A) b w U uRaw (n:=3))
    rw [spanRank,weightedBand_rank_min] at rank
    exact rank.trans (min_le_right _ _)
  intro i bi ci
  by_contra ne
  let ζ := coordinate (K:=K) i - coordinate t
  have sameReads : ∀ v ∈ treeSpace A 6, v i = v t := by
    intro x x6
    rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at x6
    obtain ⟨_,⟨a,rfl⟩,f,f6',rfl⟩ := Submodule.mem_sup.mp x6
    rw [H.six] at f6'
    obtain ⟨g,gu,P,_,rfl⟩ := HeadFiber.exists_poly f6'
    have gi : g i = 0 := (mul_eq_zero.mp (mem_ghostSpace.mp (uRaw gu) i)).resolve_left bi
    have gt : g t = 0 := (mul_eq_zero.mp (mem_ghostSpace.mp (uRaw gu) t)).resolve_left live
    simp only [Pi.add_apply,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      normTree_clockTree,ci,unit,gi,gt,weightedEval_apply,all i bi ci]
  have inW : ζ ∈ annih (treeSpace A 6) := by
    apply mem_annih.mpr
    intro x x6
    change row (coordinate i-coordinate t) x=0
    rw [row_apply,dotProduct_comm,←row_apply,map_sub,row_coordinate,row_coordinate,sub_eq_zero]
    exact sameReads x x6
  have living : ζ ∈ ghostSpace (ghostIndicator b) := mem_ghostSpace.mpr (fun j => by
    by_cases raw : b j = 0
    · have ji : j ≠ i := fun e => bi (e ▸ raw)
      have jt : j ≠ t := fun e => live (e ▸ raw)
      simp [ζ,coordinate,ji,jt]
    · simp [ghostIndicator,raw])
  have inL : ζ ∈ (zeroSpace A 5).map (diag b) := by
    rw [←weightedKernel]
    exact Submodule.mem_inf.mpr ⟨inW,living⟩
  rw [H.five] at inL
  have inBand := map_clock_head_le_weighted_band (nodes A) b w U uRaw (n:=2) inL
  have zero := weightedBand_single_clock_eq_zero sites inBand (a:=1) (fun j off => by
    have ji : j ≠ i := fun e => off (e.symm ▸ ci)
    have jt : j ≠ t := fun e => off (e.symm ▸ unit)
    simp [ζ,coordinate,ji,jt])
  have n := congrFun zero i
  simp [ζ,coordinate,ne] at n

/-- The stable seven-zero chart admits no grade-six marker
with nonzero ordinary living projection confined to the unit
abscissa. The terminal covector gives the sole remaining read. -/
theorem actual_minimum_stable_seven_unit_marker_raw
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6 = 6) {t : Fin 18} (live : b t ≠ 0)
    (unit : nodes A t = 1)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card = 7)
    {v : Fin 18 → K} (v6 : v ∈ treeSpace A 6)
    (only : ∀ i, b i ≠ 0 → nodes A i ≠ 1 → v i = 0) :
    v ∈ ghostSpace b := by
  have unique := actual_minimum_stable_seven_living_unit_unique strict ho f6 live unit same seven
  obtain ⟨q,q5,qt⟩ := actual_minimum_stable_seven_unit_terminal_quintic
    strict ho f6 live unit same seven
  have paid : diag b q ∈ annih (treeSpace A 6) :=
    paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem q5)
  have sum := mem_annih.mp paid v v6
  change (∑ j, b j*q j*v j) = 0 at sum
  have no (i : Fin 18) (it : i ≠ t) (bi : b i ≠ 0) : v i = 0 :=
    only i bi (fun ci => it (unique i bi ci))
  rw [Finset.sum_eq_single t (fun j _ jt => by
    by_cases bj : b j = 0
    · rw [bj,zero_mul,zero_mul]
    · rw [no j jt bj,mul_zero]) (by simp)] at sum
  have vt : v t = 0 := (mul_eq_zero.mp sum).resolve_left (mul_ne_zero live qt)
  apply mem_ghostSpace.mpr
  intro i
  by_cases bi : b i = 0
  · rw [bi,zero_mul]
  · by_cases it : i=t
    · rw [it,vt,mul_zero]
    · rw [no i it bi,mul_zero]

#print axioms actual_minimum_stable_seven_living_unit_unique
#print axioms actual_minimum_stable_seven_unit_marker_raw

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
