module

public import ERK12WidthEighteenMinimumStableDelayedUnitConstruct
public import ERK12WidthEighteenAlignedStableSevenExit
public import ERK12WidthEighteenMinimumRetainedCompensatedRead
public import ERK12WidthEighteenSaturatedRead

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The late marker in the stable delayed length-two chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem minimum_origin_clock_charge_as_masked_row {s : ℕ} (b y v : Fin s → K) (a : K) :
    clockCharge b y v a = row (fun i => if y i = a then b i else 0) v := by
  simp only [clockCharge,clockPart,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : y i=a <;> simp [e]

/-- A saturated paid retraction in the original stable delayed
length-two chart already yields a true late living-unit marker.
Otherwise the reciprocal and unit tests force every exterior read
active and distinct, contradicting the original Newton exit. -/
theorem actual_minimum_stable_delayed_saturated_unit_marker
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (k6 : WidthGhostRank A b 6=3)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (H : MinimumLiveHead A 2 U w) (raw : U≤ghostSpace b)
    {ρ : Fin 18→K} (ρW : ρ∈annih (treeSpace A 6)) (ρt : ρ t≠0)
    (split : annih (treeSpace A 6)=back A b 4⊔K∙ρ)
    (Q : SharpPaidRetraction A b) (ker : StableSevenRetractionKernel Q)
    {cut : Fin 18} (sat : SaturatedRawTail Q cut) :
    ∃ T : Fin 18→K,MinimumStableRetainedUnitMarker A b Q cut T := by
  by_contra none
  have P := actual_minimum_protected_aligned strict ho last D
  have many := actual_minimum_stable_delayed_head_clock_floor ho f6 k6 D H raw
  let h := quadraticSeed A b
  let y := reflectedClock A
  let S := retainedAtOrAfter Q.kept cut
  let E := sharpRetainedExterior Q cut
  have yt0 : y t=0 := by rw [P.lastPhysical]; exact P.terminal
  have hT : t∈S := by
    rw [P.lastPhysical]
    exact mem_retainedAtOrAfter.mpr ⟨Q.living_kept P.lastLive,Fin.le_last _⟩
  have rawTail (i : Fin 18) (hi : i∈E) (raw : b i=0) : i∈sharpRetainedRawTail Q cut := by
    obtain ⟨kept,after⟩ := mem_retainedAtOrAfter.mp (Finset.mem_erase.mp hi).2
    exact mem_sharpRetainedRawTail.mpr ⟨kept,after,raw⟩
  have notTerminal {i : Fin 18} (hi : i∈E) : i≠t :=
    fun e => (Finset.mem_erase.mp hi).1 (e.trans P.lastPhysical)
  have liftSupport {v : Fin 18→K} (supp : ∀ i∉E,v i=0) (i : Fin 18) (no : i∉S) : v i=0 :=
    supp i (fun hi=>no (Finset.mem_erase.mp hi).2)
  have unitVeto {v : Fin 18→K} (supp : ∀ i∉E,v i=0)
      (localized : ∀ i,v i≠0→y i=0)
      (balanced : ∀ L : K[X],row (weightedEval y h L) v=0)
      {i : Fin 18} (hi : i∈E) (bi : b i≠0) (vi : v i≠0) : False :=
    none (actual_minimum_stable_delayed_unit_balance_marker strict ho D split ρt
      H raw many sat.physical hT (liftSupport supp) localized balanced (notTerminal hi) bi vi)
  have veto {v : Fin 18 → K} {a : K} (an : a≠0)
      (support : ∀ i∉E,v i=0)
      (localized : ∀ i,v i≠0 → y i=a)
      (balanced : ∀ F : K[X],row (weightedEval y h F) v=0)
      (mass : clockCharge b y v a≠0) : False := by
    let z := v-(row ρ v/ρ t) • coordinate (K:=K) t
    have z6 : z∈treeSpace A 6 := minimum_origin_balanced_compensate_E6 D split ρt balanced
    have other {i : Fin 18} (it : i≠t) : z i=v i := by simp [z,coordinate,it]
    have s (i : Fin 18) (off : i∉S) : z i=0 := by
      have it : i≠t := by
        intro eq
        subst i
        exact off hT
      rw [other it]
      exact support i (fun hi=>off (Finset.mem_erase.mp hi).2)
    have localizedZ (i : Fin 18) (zi : z i≠0) : y i=0 ∨ y i=a := by
      by_cases it : i=t
      · exact Or.inl (it.symm ▸ yt0)
      · exact Or.inr (localized i (other it ▸ zi))
    have zero := actual_minimum_retained_compensated_nonunit_read_zero strict ho P Q
      sat.physical z6 s an localizedZ
    rw [show clockCharge b y z a=clockCharge b y v a from by
      rw [minimum_origin_clock_charge_as_masked_row,minimum_origin_clock_charge_as_masked_row]
      change row _ (v-(row ρ v/ρ t) • coordinate t)=_
      rw [map_sub,map_smul,row_coordinate,yt0,if_neg an.symm,smul_zero,sub_zero]] at zero
    exact mass zero
  have active (i : Fin 18) (hi : i∈E) : h i≠0 := by
    by_cases bi : b i=0
    · exact sat.active i (rawTail i hi bi)
    · intro hz
      let v := coordinate (K:=K) i
      have supp (j : Fin 18) (off : j∉E) : v j=0 := by
        have ne : j≠i := fun e=>off (e.symm ▸ hi)
        simp [v,coordinate,ne]
      have loc (j : Fin 18) (nonzero : v j≠0) : y j=y i := by
        by_cases e : j=i
        · rw [e]
        · exact (nonzero (by simp [v,coordinate,e])).elim
      have balance (L : K[X]) : row (weightedEval y h L) v=0 := by
        rw [show v=coordinate i from rfl,row_coordinate,weightedEval_apply,hz,mul_zero]
      by_cases a0 : y i=0
      · exact unitVeto supp (fun j nz=>(loc j nz).trans a0) balance hi bi
          (by simp [v,coordinate])
      · apply veto (v:=v) (a:=y i) a0 supp loc balance
        rw [minimum_origin_clock_charge_as_masked_row,show v=coordinate i from rfl,
          row_coordinate,if_pos rfl]
        exact bi
  have distinct : Set.InjOn (reflectedClock A) (sharpRetainedExterior Q cut : Set (Fin 18)) := by
    intro i hi j hj c
    change i∈E at hi
    change j∈E at hj
    have cy : y i=y j := c
    by_contra different
    have hiH := active i hi
    have hjH := active j hj
    have bothRaw : ¬(b i=0 ∧ b j=0) := fun raw =>
      different (sat.distinct (rawTail i hi raw.1) (rawTail j hj raw.2) c)
    let v := h j • coordinate (K:=K) i-h i • coordinate j
    have supp (k : Fin 18) (outside : k∉E) : v k=0 := by
      have ki : k≠i := fun e=>outside (e.symm ▸ hi)
      have kj : k≠j := fun e=>outside (e.symm ▸ hj)
      simp [v,coordinate,ki,kj]
    have loc (k : Fin 18) (nonzero : v k≠0) : y k=y i := by
      by_cases ki : k=i
      · rw [ki]
      · by_cases kj : k=j
        · rw [kj]
          exact cy.symm
        · exact (nonzero (by simp [v,coordinate,ki,kj])).elim
    have balanced (L : K[X]) : row (weightedEval y h L) v=0 := by
      simp only [v,map_sub,map_smul,smul_eq_mul,row_coordinate,weightedEval_apply,cy]
      ring
    by_cases atUnit : y i=0
    · by_cases bi : b i=0
      · have bj : b j≠0 := fun z=>bothRaw ⟨bi,z⟩
        exact unitVeto supp (fun k nz=>(loc k nz).trans atUnit) balanced hj bj
          (by simpa [v,coordinate,Ne.symm different] using (neg_ne_zero.mpr hiH))
      · exact unitVeto supp (fun k nz=>(loc k nz).trans atUnit) balanced hi bi
          (by simpa [v,coordinate,different] using hjH)
    · have mass : b i*h j-b j*h i≠0 := by
        by_cases bi : b i=0
        · have bj : b j≠0 := fun z=>bothRaw ⟨bi,z⟩
          rw [bi,zero_mul,zero_sub,neg_ne_zero]
          exact mul_ne_zero bj hiH
        · by_cases bj : b j=0
          · rw [bj,zero_mul,sub_zero]
            exact mul_ne_zero bi hjH
          · exact actual_minimum_stable_delayed_nonunit_active_ratios_different ho D H raw different atUnit c bi bj hjH
      apply veto atUnit supp loc balanced
      rw [minimum_origin_clock_charge_as_masked_row]
      simp only [v,map_sub,map_smul,smul_eq_mul,row_coordinate,cy,ite_true]
      simpa only [mul_comm] using mass

  exact actual_minimum_retained_distinct_active_newton_false strict ho f6 D P Q sat.physical
    ker ρW ρt active distinct

/-- The genuine late unit marker is forced in every delayed stable
length-two raw-core chart, independently of the raw origin debit. -/
theorem actual_minimum_stable_delayed_has_retained_unit_marker
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (k6 : WidthGhostRank A b 6=3)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (H : MinimumLiveHead A 2 U w) (raw : U≤ghostSpace b)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b) :
    ∃ Q : SharpPaidRetraction A b,StableSevenRetractionKernel Q ∧
      ∃ cut : Fin 18,SharpRetainedCut Q.kept cut ∧
      ∃ T : Fin 18→K,MinimumStableRetainedUnitMarker A b Q cut T := by
  obtain ⟨ρ,ρW,ρt,split⟩ := minimum_stable_delayed_exists_terminal_dual D
  rcases actual_minimum_stable_delayed_retraction_or_unit_marker
    strict ho f6 k6 last D H raw same split ρt with marker|saturated
  · exact marker
  · obtain ⟨Q,ker,cut,sat⟩ := saturated
    exact ⟨Q,ker,cut,sat.physical,
      actual_minimum_stable_delayed_saturated_unit_marker strict ho f6 k6 last D H raw
        ρW ρt split Q ker sat⟩

/-- Native ingress to the exact-six delayed stable forward chart.
The returned original marker is not assumed to be a literal axis,
nor are its raw rows assumed to have unit clocks. -/
theorem actual_minimum_aligned_stable_six_delayed_unit_marker
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b=0) (absent : coordinate (K:=K) t∉treeSpace A 6)
    (same : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b)
    (six : (physicalZeroSites b).card=6) :
    ∃ Q : SharpPaidRetraction A b,StableSevenRetractionKernel Q ∧
      ∃ cut : Fin 18,SharpRetainedCut Q.kept cut ∧
      ∃ T : Fin 18→K,MinimumStableRetainedUnitMarker A b Q cut T := by
  have D := actual_minimum_aligned_delayed strict ho f6 last first absent
  obtain ⟨r,U,w,H⟩ := actual_minimum_live_head strict ho f6
  have census := (actual_minimum_stable_raw_high_census strict ho f6 same).2.2 (by omega)
  obtain ⟨r2,core⟩ := census.2 H
  subst r
  have raw : U≤ghostSpace b := by rw [core]; exact inf_le_right
  have k6 : WidthGhostRank A b 6=3 := by
    change Module.finrank K (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))=3
    rw [←same]
    exact census.1
  exact actual_minimum_stable_delayed_has_retained_unit_marker strict ho f6 k6 last D H raw same

#print axioms actual_minimum_stable_delayed_saturated_unit_marker
#print axioms actual_minimum_stable_delayed_has_retained_unit_marker
#print axioms actual_minimum_aligned_stable_six_delayed_unit_marker

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
