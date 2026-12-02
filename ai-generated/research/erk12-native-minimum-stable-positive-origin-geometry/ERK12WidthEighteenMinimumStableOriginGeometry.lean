module

public import ERK12WidthEighteenMinimumStableOriginRetraction
public import ERK12WidthEighteenMinimumStableOriginUnitCompensation
public import ERK12WidthEighteenMinimumRetainedCompensatedRead
public import ERK12WidthEighteenSaturatedRead

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Activity and distinctness on the positive-origin retained exterior -/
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

private theorem minimum_origin_nonunit_active_clock_ratio
    (ho : HasOrder 12 A b) {t : Fin 18}
    {U : Submodule K (Fin 18 → K)} {w : Fin 18 → K}
    (F : MinimumStableOriginFrame A b t U w)
    {i j : Fin 18} (ij : i≠j)
    (ci : reflectedClock A i≠0) (clock : reflectedClock A i=reflectedClock A j)
    (bi : b i≠0) (bj : b j≠0) (hj : quadraticSeed A b j≠0) :
    b i*quadraticSeed A b j-b j*quadraticSeed A b i≠0 := by
  let D := F.delayed
  let h := quadraticSeed A b
  let y := reflectedClock A
  have yc : y i=y j := clock
  let δ := diag b w-diag b (diag (nodes A) w)
  have δW : δ∈annih (treeSpace A 6) :=
    (annih (treeSpace A 6)).sub_mem
      (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem F.quintic))
      (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem F.nextQuintic))
  have literal (k : Fin 18) : δ k=y k*b k*w k := by
    simp only [δ,y,diag_apply,Pi.sub_apply,reflectedClock,Pi.one_apply]
    ring
  have δzero : δ t=0 := by
    rw [literal]
    change (1-nodes A t)*b t*w t=0
    rw [D.terminalUnit,sub_self,zero_mul,zero_mul]
  have mem : δ∈back A b 4 := by
    rw [D.measured.backFull]
    exact mem_zeroAt.mpr ⟨δW,δzero⟩
  rw [D.hBand 4 (by decide)] at mem
  obtain ⟨L,_,read⟩ := mem_weightedBand.mp mem
  have dis (k : Fin 18) : δ k=L.eval (y k)*h k := by
    simpa only [weightedEval_apply,y,h] using (congrFun read k).symm
  intro zero
  have eq : b i*h j=b j*h i := sub_eq_zero.mp zero
  have sameW : w i=w j := by
    apply mul_left_cancel₀ (mul_ne_zero ci (mul_ne_zero bi hj) :
      y i*(b i*h j)≠0)
    calc
      _ = δ i*h j := by rw [literal]; ring
      _ = δ j*h i := by rw [dis i,dis j,yc]; ring
      _ = (y i*(b j*h i))*w j := by rw [literal,←yc]; ring
      _ = _ := by rw [←eq]
  have ni : nodes A i=nodes A j := by
    change (1:K)-nodes A i=(1:K)-nodes A j at clock
    linear_combination -clock
  have unit : nodes A i≠1 := by
    intro e
    apply ci
    change (1:K)-nodes A i=0
    rw [e,sub_self]
  exact ij (actual_minimum_delayed_nonunit_living_amplitude_inj ho D F.head F.core
    unit bi bj rfl ni.symm sameW)

/-- After the true raw-pool retraction has saturated, the five
retained exterior rows in the positive-origin stable chart are
all h-active and have pairwise distinct original reflected clocks.
The proof does not claim these properties before the retraction. -/
theorem actual_minimum_aligned_stable_positive_origin_active_distinct_retained
    (strict : ∀ i j,i≤j→ A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (k6 : WidthGhostRank A b 6=3)
    {t : Fin 18} (last : LastActive b t) {U : Submodule K (Fin 18 → K)}
    {w : Fin 18 → K} (F : MinimumStableOriginFrame A b t U w)
    (Q : SharpPaidRetraction A b)
    {cut : Fin 18} (sat : SaturatedRawTail Q cut) :
    (∀ i∈sharpRetainedExterior Q cut,quadraticSeed A b i≠0) ∧
      Set.InjOn (reflectedClock A) (sharpRetainedExterior Q cut : Set (Fin 18)) := by
  let D := F.delayed
  have P := actual_minimum_protected_aligned strict ho last D
  let h := quadraticSeed A b
  let y := reflectedClock A
  let S := retainedAtOrAfter Q.kept cut
  let E := sharpRetainedExterior Q cut
  let ρ := diag b w
  have ρt : ρ t≠0 := mul_ne_zero last.live F.terminal
  have yt0 : y t=0 := by rw [P.lastPhysical]; exact P.terminal
  have hT : t∈S := by
    rw [P.lastPhysical]
    exact mem_retainedAtOrAfter.mpr ⟨Q.living_kept P.lastLive,Fin.le_last _⟩
  have rawTail (i : Fin 18) (hi : i∈E) (raw : b i=0) : i∈sharpRetainedRawTail Q cut := by
    obtain ⟨kept,after⟩ := mem_retainedAtOrAfter.mp (Finset.mem_erase.mp hi).2
    exact mem_sharpRetainedRawTail.mpr ⟨kept,after,raw⟩
  have notTerminal {i : Fin 18} (hi : i∈E) : i≠t :=
    fun e => (Finset.mem_erase.mp hi).1 (e.trans P.lastPhysical)
  have zeroOutside : (0:Fin 18)∉S := by
    intro at0
    have c0 := (mem_retainedAtOrAfter.mp at0).2
    exact sat.physical.nonOrigin (le_antisymm c0 (Fin.zero_le _))
  have count : S.card≤6 := by
    change (retainedAtOrAfter Q.kept cut).card≤6
    rw [retainedAtOrAfter_card sat.physical.kept,sat.physical.five]
  have liftSupport {v : Fin 18→K} (supp : ∀ i∉E,v i=0) (i : Fin 18) (no : i∉S) : v i=0 :=
    supp i (fun hi=>no (Finset.mem_erase.mp hi).2)
  have unitVeto {v : Fin 18→K} (supp : ∀ i∉E,v i=0)
      (localized : ∀ i,v i≠0→y i=0)
      (balanced : ∀ L : K[X],row (weightedEval y h L) v=0) :
      ∀ i∈E,b i≠0→v i=0 := by
    intro i hi bi
    exact actual_minimum_positive_origin_balanced_unit_short_no_living
      strict ho f6 k6 last F count hT zeroOutside (liftSupport supp) localized balanced i (notTerminal hi) bi
  have veto {v : Fin 18 → K} {a : K} (an : a≠0)
      (support : ∀ i∉E,v i=0)
      (localized : ∀ i,v i≠0 → y i=a)
      (balanced : ∀ F : K[X],row (weightedEval y h F) v=0)
      (mass : clockCharge b y v a≠0) : False := by
    let z := v-(row ρ v/ρ t) • coordinate (K:=K) t
    have z6 : z∈treeSpace A 6 := minimum_origin_balanced_compensate_E6 D F.split ρt balanced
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
      · have zero := unitVeto supp (fun j nz=>(loc j nz).trans a0) balance i hi bi
        simpa [v,coordinate] using zero
      · apply veto (v:=v) (a:=y i) a0 supp loc balance
        rw [minimum_origin_clock_charge_as_masked_row,show v=coordinate i from rfl,
          row_coordinate,if_pos rfl]
        exact bi
  refine ⟨active,?_⟩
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
  · have z := unitVeto supp (fun k nz=>(loc k nz).trans atUnit) balanced
    by_cases bi : b i=0
    · have bj : b j≠0 := fun z=>bothRaw ⟨bi,z⟩
      have gone : -(h i)=0 := by simpa [v,coordinate,Ne.symm different] using z j hj bj
      exact hiH (neg_eq_zero.mp gone)
    · have gone : h j=0 := by simpa [v,coordinate,different] using z i hi bi
      exact hjH gone
  · have mass : b i*h j-b j*h i≠0 := by
      by_cases bi : b i=0
      · have bj : b j≠0 := fun z=>bothRaw ⟨bi,z⟩
        rw [bi,zero_mul,zero_sub,neg_ne_zero]
        exact mul_ne_zero bj hiH
      · by_cases bj : b j=0
        · rw [bj,zero_mul,sub_zero]
          exact mul_ne_zero bi hjH
        · exact minimum_origin_nonunit_active_clock_ratio ho F different atUnit c bi bj hjH
    apply veto atUnit supp loc balanced
    rw [minimum_origin_clock_charge_as_masked_row]
    simp only [v,map_sub,map_smul,smul_eq_mul,row_coordinate,cy,ite_true]
    simpa only [mul_comm] using mass

#print axioms actual_minimum_aligned_stable_positive_origin_active_distinct_retained

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
