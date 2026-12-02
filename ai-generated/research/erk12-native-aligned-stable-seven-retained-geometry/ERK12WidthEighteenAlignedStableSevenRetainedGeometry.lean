module

public import ERK12WidthEighteenAlignedStableSevenRetraction
public import ERK12WidthEighteenMinimumRetainedCompensatedRead
public import ERK12WidthEighteenSaturatedRead

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Activity and distinctness on the actual stable-seven retained exterior -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.OneEscape RKCert.Endpoint RKCert.Endpoint.WeightedClock
open ERK11PaidPrefix ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem clock_charge_as_masked_row {s : ℕ} (b y v : Fin s → K) (a : K) :
    clockCharge b y v a = row (fun i => if y i = a then b i else 0) v := by
  simp only [clockCharge,clockPart,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : y i=a <;> simp [e]

private theorem balanced_banks_mem_E6
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) {ρ v : Fin 18 → K}
    (split : annih (treeSpace A 6) = back A b 4 ⊔ K ∙ ρ)
    (hbank : ∀ P : K[X], row (weightedEval (reflectedClock A) (quadraticSeed A b) P) v = 0)
    (dual : row ρ v = 0) : v ∈ treeSpace A 6 := by
  rw [←annih_annih (treeSpace A 6)]
  apply mem_annih.mpr
  intro z zW
  rw [split] at zW
  obtain ⟨w,wB,x,xline,rfl⟩ := Submodule.mem_sup.mp zW
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp xline
  rw [D.hBand 4 (by decide)] at wB
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp wB
  have r0 : row v (weightedEval (reflectedClock A) (quadraticSeed A b) P) = 0 := by
    rw [row_apply,dotProduct_comm,←row_apply]
    exact hbank P
  have r1 : row v ρ = 0 := by rw [row_apply,dotProduct_comm,←row_apply]; exact dual
  rw [map_add,map_smul,r0,r1,smul_zero,add_zero]

private theorem balanced_compensate_E6
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) {ρ v : Fin 18 → K}
    (split : annih (treeSpace A 6) = back A b 4 ⊔ K ∙ ρ) (live : ρ t ≠ 0)
    (hbank : ∀ P : K[X], row (weightedEval (reflectedClock A) (quadraticSeed A b) P) v = 0) :
    v - (row ρ v / ρ t) • coordinate t ∈ treeSpace A 6 := by
  apply balanced_banks_mem_E6 D split
  · intro P
    rw [map_sub,map_smul,row_coordinate,weightedEval_apply,D.hTerminalZero,mul_zero,hbank P,
      smul_zero,sub_zero]
  · rw [map_sub,map_smul,row_coordinate,smul_eq_mul,div_mul_cancel₀ _ live,sub_self]

private theorem stable_seven_same_active_clock_ratio
    (strict : ∀ i j,i≤j→ A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card=7) {q : Fin 18→K} (q5 : q∈zeroSpace A 5)
    (split : annih (treeSpace A 6)=back A b 4⊔K∙diag b q)
    {i j : Fin 18} (ij : i≠j) (i0 : i≠0) (j0 : j≠0)
    (ci : reflectedClock A i≠0) (clock : reflectedClock A i=reflectedClock A j)
    (bi : b i≠0) (bj : b j≠0)
    (hi : quadraticSeed A b i≠0) (hj : quadraticSeed A b j≠0) :
    b i*quadraticSeed A b j-b j*quadraticSeed A b i≠0 := by
  let h := quadraticSeed A b
  let y := reflectedClock A
  have yc : y i=y j := clock
  obtain ⟨r,U,w,H⟩ := actual_minimum_live_head strict ho f6
  obtain ⟨r2,uEq⟩ :=
    ((actual_minimum_stable_raw_high_census strict ho f6 same).2.2 (by omega)).2 H
  subst r
  have uRaw : U≤ghostSpace b := by rw [uEq]; exact inf_le_right
  have wP := (clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) 2).mp H.five.ge
  have w5 : w∈zeroSpace A 5 := by
    have g := wP.2 0 (by decide)
    rw [pow_zero] at g
    exact g
  have cw5 : diag (nodes A) w∈zeroSpace A 5 := by
    simpa only [pow_one] using wP.2 1 (by decide)
  let δ := diag b w-diag b (diag (nodes A) w)
  have δW : δ∈annih (treeSpace A 6) :=
    (annih (treeSpace A 6)).sub_mem
      (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem w5))
      (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem cw5))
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
  rw [H.five] at q5
  obtain ⟨g,gU,F,_,qrep⟩ := HeadFiber.exists_poly q5
  have ni : nodes A i=nodes A j := by
    change (1:K)-nodes A i=(1:K)-nodes A j at clock
    linear_combination -clock
  have qeq : q i=q j := by
    have gi : g i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp (uRaw gU) i)).resolve_left bi
    have gj : g j=0 := (mul_eq_zero.mp (mem_ghostSpace.mp (uRaw gU) j)).resolve_left bj
    rw [qrep]
    simp only [Pi.add_apply,gi,gj,zero_add,weightedEval_apply,ni,sameW]
  let v := h j • coordinate (K:=K) i-h i • coordinate j
  have hw (P : K[X]) : row (weightedEval y h P) v=0 := by
    simp only [v,map_sub,map_smul,smul_eq_mul,row_coordinate,weightedEval_apply,yc]
    ring
  have rwq : row (diag b q) v=0 := by
    simp only [v,map_sub,map_smul,smul_eq_mul,row_coordinate,diag_apply,qeq]
    linear_combination q j*eq
  have v6 : v∈treeSpace A 6 := balanced_banks_mem_E6 D split hw rwq
  have anchor : v 0=0 := by simp [v,coordinate,Ne.symm i0,Ne.symm j0]
  have vp : v∈zeroSpace A 6 := by
    apply origin_paid_probes_pure strict ho (q:=6) (by decide) (by decide) v6 anchor
    intro k _
    simp only [v,map_sub,map_smul,smul_eq_mul,probe,row_coordinate,ni]
    linear_combination (nodes A j)^k*eq
  have raw : v∈ghostSpace b := actual_minimum_stable_seven_small_pure_support_raw
    strict ho f6 last.live D.terminalUnit same seven vp
    (S:={i,j}) (by simp [ij]) (fun k out=>by
      have ki : k≠i := fun e=>out (by simp [e])
      have kj : k≠j := fun e=>out (by simp [e])
      simp [v,coordinate,ki,kj])
  have vI : v i=h j := by simp [v,coordinate,ij]
  have h0 := mem_ghostSpace.mp raw i
  rw [vI] at h0
  exact (mul_ne_zero bi hj) h0

/-- After the true raw-pool retraction has saturated, the five
retained exterior rows in the aligned stable seven-zero chart are
all h-active and have pairwise distinct original reflected clocks.
The proof does not claim these properties before the retraction. -/
theorem actual_minimum_aligned_stable_seven_active_distinct_retained
    (strict : ∀ i j,i≤j→ A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (first : firstSeed A b=0)
    (same : (zeroSpace A 5 ⊓ ghostSpace b : Submodule K (Fin 18 → K)) =
      zeroSpace A 6 ⊓ ghostSpace b)
    (seven : (physicalZeroSites b).card=7) (Q : SharpPaidRetraction A b)
    {cut : Fin 18} (sat : SaturatedRawTail Q cut) :
    (∀ i∈sharpRetainedExterior Q cut,quadraticSeed A b i≠0) ∧
      Set.InjOn (reflectedClock A) (sharpRetainedExterior Q cut : Set (Fin 18)) := by
  obtain ⟨_,D,_,_⟩ :=
    actual_minimum_aligned_stable_seven_raw_marks strict ho f6 last first same seven
  have P := actual_minimum_protected_aligned strict ho last D
  obtain ⟨q,q5,qt,split⟩ :=
    actual_minimum_aligned_stable_seven_terminal_split strict ho f6 last first same seven
  let h := quadraticSeed A b
  let y := reflectedClock A
  let S := retainedAtOrAfter Q.kept cut
  let E := sharpRetainedExterior Q cut
  let ρ := diag b q
  have ρt : ρ t≠0 := mul_ne_zero last.live qt
  have yt0 : y t=0 := by rw [P.lastPhysical]; exact P.terminal
  have hT : t∈S := by
    rw [P.lastPhysical]
    exact mem_retainedAtOrAfter.mpr ⟨Q.living_kept P.lastLive,Fin.le_last _⟩
  have rawTail (i : Fin 18) (hi : i∈E) (raw : b i=0) : i∈sharpRetainedRawTail Q cut := by
    obtain ⟨kept,after⟩ := mem_retainedAtOrAfter.mp (Finset.mem_erase.mp hi).2
    exact mem_sharpRetainedRawTail.mpr ⟨kept,after,raw⟩
  have notTerminal {i : Fin 18} (hi : i∈E) : i≠t :=
    fun e => (Finset.mem_erase.mp hi).1 (e.trans P.lastPhysical)
  have notOrigin {i : Fin 18} (hi : i∈E) : i≠0 := by
    intro e
    have ge := (mem_retainedAtOrAfter.mp (Finset.mem_erase.mp hi).2).2
    rw [e] at ge
    exact sat.physical.nonOrigin (le_antisymm ge (Fin.zero_le _))
  have unique := actual_minimum_stable_seven_living_unit_unique
    strict ho f6 last.live D.terminalUnit same seven
  have offUnit {i : Fin 18} (hi : i∈E) (bi : b i≠0) : y i≠0 := by
    intro e
    change (1:K)-nodes A i=0 at e
    exact notTerminal hi (unique i bi (sub_eq_zero.mp e).symm)
  have veto {v : Fin 18 → K} {a : K} (an : a≠0)
      (support : ∀ i∉E,v i=0)
      (localized : ∀ i,v i≠0 → y i=a)
      (balanced : ∀ F : K[X],row (weightedEval y h F) v=0)
      (mass : clockCharge b y v a≠0) : False := by
    let z := v-(row ρ v/ρ t) • coordinate (K:=K) t
    have z6 : z∈treeSpace A 6 := balanced_compensate_E6 D split ρt balanced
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
      rw [clock_charge_as_masked_row,clock_charge_as_masked_row]
      change row _ (v-(row ρ v/ρ t) • coordinate t)=_
      rw [map_sub,map_smul,row_coordinate,yt0,if_neg an.symm,smul_zero,sub_zero]] at zero
    exact mass zero
  have active (i : Fin 18) (hi : i∈E) : h i≠0 := by
    by_cases bi : b i=0
    · exact sat.active i (rawTail i hi bi)
    · intro hz
      let v := coordinate (K:=K) i
      apply veto (v:=v) (a:=y i) (offUnit hi bi)
      · intro j off
        have ne : j≠i := fun e=>off (e.symm ▸ hi)
        simp [v,coordinate,ne]
      · intro j nonzero
        by_cases e : j=i
        · rw [e]
        · exact (nonzero (by simp [v,coordinate,e])).elim
      · intro F
        rw [show v=coordinate i from rfl,row_coordinate,weightedEval_apply,hz,mul_zero]
      · rw [clock_charge_as_masked_row,show v=coordinate i from rfl,row_coordinate,if_pos rfl]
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
  have off : y i≠0 := by
    by_cases bi : b i=0
    · have bj : b j≠0 := fun z=>bothRaw ⟨bi,z⟩
      rw [cy]
      exact offUnit hj bj
    · exact offUnit hi bi
  have mass : b i*h j-b j*h i≠0 := by
    by_cases bi : b i=0
    · have bj : b j≠0 := fun z=>bothRaw ⟨bi,z⟩
      rw [bi,zero_mul,zero_sub,neg_ne_zero]
      exact mul_ne_zero bj hiH
    · by_cases bj : b j=0
      · rw [bj,zero_mul,sub_zero]
        exact mul_ne_zero bi hjH
      · exact stable_seven_same_active_clock_ratio strict ho f6 last D same seven
          q5 split different (notOrigin hi) (notOrigin hj) off c bi bj hiH hjH
  let v := h j • coordinate (K:=K) i-h i • coordinate j
  apply veto (v:=v) (a:=y i) off
  · intro k outside
    have ki : k≠i := fun e=>outside (e.symm ▸ hi)
    have kj : k≠j := fun e=>outside (e.symm ▸ hj)
    simp [v,coordinate,ki,kj]
  · intro k nonzero
    by_cases ki : k=i
    · rw [ki]
    · by_cases kj : k=j
      · rw [kj]
        exact cy.symm
      · exact (nonzero (by simp [v,coordinate,ki,kj])).elim
  · intro F
    simp only [v,map_sub,map_smul,smul_eq_mul,row_coordinate,weightedEval_apply,cy]
    ring
  · rw [clock_charge_as_masked_row]
    simp only [v,map_sub,map_smul,smul_eq_mul,row_coordinate,cy,ite_true]
    simpa only [mul_comm] using mass

#print axioms actual_minimum_aligned_stable_seven_active_distinct_retained

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen
