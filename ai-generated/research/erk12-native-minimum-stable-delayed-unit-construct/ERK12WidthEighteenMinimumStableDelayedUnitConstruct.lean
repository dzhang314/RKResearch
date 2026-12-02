module

public import ERK12WidthEighteenMinimumStableDelayedRetraction
public import ERK12WidthEighteenMinimumDelayedLivingFibre

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Delayed same-clock ratios and the unit-marker endpoint -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- On a nonunit original clock any two distinct living h-active
rows have different b/h ratios, even if the terminal head vanishes.
When w(t)=0 the paid terminal-zero row is bw itself; otherwise use
its reflected difference, Ybw. -/
theorem actual_minimum_stable_delayed_nonunit_active_ratios_different
    (ho : HasOrder 12 A b) {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (H : MinimumLiveHead A 2 U w) (raw : U≤ghostSpace b)
    {i j : Fin 18} (ij : i≠j)
    (off : reflectedClock A i≠0) (clock : reflectedClock A i=reflectedClock A j)
    (bi : b i≠0) (bj : b j≠0) (hj : quadraticSeed A b j≠0) :
    b i*quadraticSeed A b j-b j*quadraticSeed A b i≠0 := by
  let h := quadraticSeed A b
  let y := reflectedClock A
  have equalY : y i=y j := clock
  have p := (clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) 2).mp H.five.ge
  have w5 : w∈zeroSpace A 5 := by
    have z := p.2 0 (by decide)
    rw [pow_zero] at z
    exact z
  have cw5 : diag (nodes A) w∈zeroSpace A 5 := by simpa only [pow_one] using p.2 1 (by decide)
  let a (x : K) := if w t=0 then (1:K) else x
  let δ := if w t=0 then diag b w else diag b w-diag b (diag (nodes A) w)
  have δW : δ∈annih (treeSpace A 6) := by
    have first : diag b w∈annih (treeSpace A 6) :=
      paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem w5)
    have next : diag b (diag (nodes A) w)∈annih (treeSpace A 6) :=
      paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem cw5)
    by_cases z : w t=0
    · simpa [δ,z] using first
    · simpa [δ,z] using (annih (treeSpace A 6)).sub_mem first next
  have law (k : Fin 18) : δ k=a (y k)*b k*w k := by
    by_cases z : w t=0
    · simp [δ,a,z,diag_apply]
    · simp only [δ,a,z,ite_false,diag_apply,Pi.sub_apply,y,reflectedClock,Pi.one_apply]
      ring
  have tZero : δ t=0 := by
    rw [law]
    have y0 : y t=0 := by
      change (1:K)-nodes A t=0
      rw [D.terminalUnit,sub_self]
    by_cases z : w t=0
    · simp [z]
    · simp [a,z,y0]
  have m : δ∈back A b 4 := by
    rw [D.measured.backFull]
    exact mem_zeroAt.mpr ⟨δW,tZero⟩
  rw [D.hBand 4 (by decide)] at m
  obtain ⟨L,_,read⟩ := mem_weightedBand.mp m
  have dis (k : Fin 18) : δ k=L.eval (y k)*h k := by
    simpa only [weightedEval_apply,y,h] using (congrFun read k).symm
  have ani : a (y i)≠0 := by
    by_cases z : w t=0
    · simp [a,z]
    · simpa [a,z,y] using off
  intro zero
  have eq : b i*h j=b j*h i := sub_eq_zero.mp zero
  have amp : w i=w j := by
    apply mul_left_cancel₀ (mul_ne_zero ani (mul_ne_zero bi hj) :
      a (y i)*(b i*h j)≠0)
    calc
      _ = δ i*h j := by rw [law]; ring
      _ = δ j*h i := by rw [dis i,dis j,equalY]; ring
      _ = (a (y i)*(b j*h i))*w j := by rw [law,←equalY]; ring
      _ = _ := by rw [←eq]
  have nodesEq : nodes A i=nodes A j := by
    change (1:K)-nodes A i=(1:K)-nodes A j at clock
    linear_combination -clock
  have nonunit : nodes A i≠1 := by
    intro e
    apply off
    change (1:K)-nodes A i=0
    rw [e,sub_self]
  exact ij (actual_minimum_delayed_nonunit_living_amplitude_inj
    ho D H raw nonunit bi bj rfl nodesEq.symm amp)

/-- Any short h-balanced actual unit-fibre shape with a nonzero
living exterior entry yields a genuine late unit marker. If its
compensated ordinary mass were zero, the checked scalar model makes
it pure, and its single living label is too few to support the head. -/
theorem actual_minimum_stable_delayed_unit_balance_marker
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t)
    {ρ : Fin 18→K} (split : annih (treeSpace A 6)=back A b 4⊔K∙ρ) (rt : ρ t≠0)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (H : MinimumLiveHead A 2 U w) (rawCore : U≤ghostSpace b)
    (many : 5≤(weightedSites (nodes A) (diag b w)).card)
    {Q : SharpPaidRetraction A b} {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (inside : t∈retainedAtOrAfter Q.kept cut)
    {v : Fin 18→K} (support : ∀ i∉retainedAtOrAfter Q.kept cut,v i=0)
    (unit : ∀ i,v i≠0 → reflectedClock A i=0)
    (balanced : ∀ L : K[X],row (weightedEval (reflectedClock A) (quadraticSeed A b) L) v=0)
    {i : Fin 18} (it : i≠t) (bi : b i≠0) (vi : v i≠0) :
    ∃ T : Fin 18→K,MinimumStableRetainedUnitMarker A b Q cut T := by
  let T := v-(row ρ v/ρ t)•coordinate (K:=K) t
  have grade : T∈treeSpace A 6 := minimum_origin_balanced_compensate_E6 D split rt balanced
  have other {k : Fin 18} (kt : k≠t) : T k=v k := by simp [T,coordinate,kt]
  have late (k : Fin 18) (off : k∉retainedAtOrAfter Q.kept cut) : T k=0 := by
    have kt : k≠t := by intro e; subst k; exact off inside
    rw [other kt]
    exact support k off
  have only (k : Fin 18) (_ : b k≠0) (off : nodes A k≠1) : T k=0 := by
    have kt : k≠t := fun e=>off (e.symm ▸ D.terminalUnit)
    rw [other kt]
    by_contra nonzero
    have z := unit k nonzero
    exact off (sub_eq_zero.mp z).symm
  refine ⟨T,⟨grade,late,only,?_⟩⟩
  intro bad
  have t0 : T 0=0 := late 0 (fun h=>C.nonOrigin
    (le_antisymm (mem_retainedAtOrAfter.mp h).2 (Fin.zero_le _)))
  have pure := actual_living_unit_clock_marker_model strict ho grade t0 only
  rw [bad,mul_zero,zero_smul,sub_zero] at pure
  have sub : (activeProduct b T).image (nodes A)⊆({1}:Finset K) := by
    intro s hs
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b0,v0⟩ := mul_ne_zero_iff.mp (mem_activeProduct.mp hk)
    exact Finset.mem_singleton.mpr (by by_contra off; exact v0 (only k b0 off))
  have cap := Finset.card_le_card sub
  rw [Finset.card_singleton] at cap
  have raw : T∈ghostSpace b := minimum_stable_delayed_pure_two_living_labels_raw
    H rawCore many pure (cap.trans (by decide))
  have zero := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi
  exact vi ((other it).symm.trans zero)

#print axioms actual_minimum_stable_delayed_nonunit_active_ratios_different
#print axioms actual_minimum_stable_delayed_unit_balance_marker

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
