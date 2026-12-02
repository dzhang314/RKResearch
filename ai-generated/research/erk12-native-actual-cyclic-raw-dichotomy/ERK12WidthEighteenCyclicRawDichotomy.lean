module

public import ERK12WidthEighteenCyclicLiteralCore
public import RKWeightedClockHeadRawMask

@[expose] public section

/-! # Actual cyclic width-eighteen stable or wholly raw sextic -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]

private theorem reflected_diagonal_apply {s : ℕ} (c v : Fin s→K) :
    diag (1-c) v=v-diag c v := by
  funext i
  simp only [diag_apply,Pi.sub_apply,Pi.one_apply,sub_mul,one_mul]

private theorem clock_span_reflect {s : ℕ} (c : Fin s→K) (V : Submodule K (Fin s→K)) :
    V⊔V.map (diag c)=V⊔V.map (diag (1-c)) := by
  apply le_antisymm
  · apply sup_le le_sup_left
    rintro _ ⟨v,hv,rfl⟩
    have e : diag c v=v-diag (1-c) v := by rw [reflected_diagonal_apply,sub_sub_cancel]
    rw [e]
    let W := V⊔V.map (diag (1-c))
    exact W.sub_mem ((show V≤W from le_sup_left) hv)
      ((show V.map (diag (1-c))≤W from le_sup_right) (Submodule.mem_map_of_mem hv))
  · apply sup_le le_sup_left
    rintro _ ⟨v,hv,rfl⟩
    rw [reflected_diagonal_apply]
    let W := V⊔V.map (diag c)
    exact W.sub_mem ((show V≤W from le_sup_left) hv)
      ((show V.map (diag c)≤W from le_sup_right) (Submodule.mem_map_of_mem hv))

/-- Replacing the clock by one minus the clock does not change a
head span, at any finite number of marks. -/
theorem clock_head_reflect {s : ℕ} (c : Fin s→K) (U : Submodule K (Fin s→K))
    (w : Fin s→K) (stable : U.map (diag c)≤U) (n : ℕ) :
    chain (diag c) U w n=chain (diag (1-c)) U w n := by
  have reflected : U.map (diag (1-c))≤U := by
    rintro _ ⟨v,hv,rfl⟩
    rw [reflected_diagonal_apply]
    exact U.sub_mem hv (stable (Submodule.mem_map_of_mem hv))
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases nz : n=0
    · subst n
      simp only [chain,pow_zero,one_apply_eq_self]
    · rw [←clock_chain_next stable (Nat.pos_of_ne_zero nz),
        ←clock_chain_next reflected (Nat.pos_of_ne_zero nz),ih]
      exact clock_span_reflect c _

/-- The visible alternative records the original physical core and
its nonzero reflected polynomial profile, not an averaged mask. -/
structure CyclicVisibleRawMask (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (r : ℕ) (U : Submodule K (Fin 18→K)) (w : Fin 18→K) : Prop where
  head : MinimumLiveHead A r U w
  physicalCore : U=ghostSpace (cyclicInternalNullWeights A b)
  physicalRank : finrank K U=(physicalZeroSites (cyclicInternalNullWeights A b)).card
  visible : ¬zeroSpace A 6≤ghostSpace b
  fiveRaw : zeroSpace A 5⊓ghostSpace b=U
  sixRaw : zeroSpace A 6⊓ghostSpace b=U
  profile : ∃ P : K[X], P≠0 ∧ P.natDegree≤finrank K U ∧
    weightedEval (reflectedClock A) (firstSeed A b) P=b*w

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Six genuine distinct first residual clocks suffice for the
stable-or-wholly-raw dispatch in the actual cyclic chart. No
twelve-clock census, positivity, or unused-stage exclusion is used. -/
theorem actual_minimum_cyclic_raw_mask_dichotomy
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1) :
    zeroSpace A 6≤ghostSpace b ∨ ∃ r U w, CyclicVisibleRawMask A b r U w := by
  let Y := diag (reflectedClock A)
  let g := firstSeed A b
  by_cases wholly : zeroSpace A 6≤ghostSpace b
  · exact Or.inl wholly
  right
  obtain ⟨r,U,w,head⟩ := actual_minimum_live_head strict ho f6
  obtain ⟨physical,card⟩ := actual_minimum_cyclic_literal_core strict ho f6
    nonaligned noEigen escape head
  have coreRaw : U≤ghostSpace b := by
    rw [physical]
    intro v hv
    apply mem_ghostSpace.mpr
    intro i
    by_cases z : b i=0
    · rw [z,zero_mul]
    · have active : cyclicInternalNullWeights A b i≠0 :=
        fun e=>z ((cyclic_internal_null_weights_zero i).mp e).2.1
      rw [show v i=0 from (mul_eq_zero.mp (mem_ghostSpace.mp hv i)).resolve_left active,mul_zero]
  have five : zeroSpace A 5=chain Y U w r :=
    head.five.trans (clock_head_reflect (nodes A) U w head.stable r)
  have six : zeroSpace A 6=chain Y U w (r+1) :=
    head.six.trans (clock_head_reflect (nodes A) U w head.stable (r+1))
  obtain ⟨flags,many⟩ := actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape
  have many' : 5<(weightedSites (reflectedClock A) g).card := by
    change 6≤(weightedSites (reflectedClock A) g).card at many
    omega
  have paid (a : ℕ) (ar : a<r) : b*((Y^a) w)∈weightedBand (reflectedClock A) g 5 := by
    have E : (Y^a) w∈zeroSpace A 5 := by
      rw [five]
      exact ((clock_chain_le_iff (T:=Y) (U:=U) (w:=w) r).mp le_rfl).2 a ar
    have z := paid_pure_weighted_image (m:=5) (n:=6) ho (by decide)
      (Submodule.mem_map_of_mem E)
    change b*((Y^a) w)∈annih (treeSpace A 6) at z
    have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
    rwa [←T.measured.backFull,flags 4 (by decide)] at z
  have rp : 0<r := by have := head.lengthLower; omega
  have st := HeadFiber.weighted_clock_head_raw_dichotomy (r:=r) rp many' coreRaw paid
  change (chain Y U w (r+1)≤ghostSpace b ∨ chain Y U w (r+1)⊓ghostSpace b=U) at st
  rw [←six] at st
  have eq6 := st.resolve_left wholly
  have eq5 : zeroSpace A 5⊓ghostSpace b=U := by
    apply le_antisymm
    · rw [←eq6]
      exact inf_le_inf (zeroSpace_mono A (by decide)) le_rfl
    · exact le_inf head.inside coreRaw
  obtain ⟨P,read,degree⟩ := HeadFiber.weighted_clock_head_profile (r:=r) rp many' paid
  have pn : P≠0 := by
    intro zero
    have zeroW : b*w=0 := by rw [←read,zero,map_zero]
    apply wholly
    rw [six]
    apply (clock_chain_le_iff _).mpr
    refine ⟨coreRaw,fun a _=>?_⟩
    apply mem_ghostSpace.mpr
    intro i
    have h := congrFun zeroW i
    simp only [Pi.mul_apply,Pi.zero_apply] at h
    rw [show (Y^a) w i=(reflectedClock A i)^a*w i from HeadFiber.clock_power_value _ _ _ _]
    linear_combination (reflectedClock A i)^a*h
  have pd := degree.resolve_left pn
  have degreeU : P.natDegree≤finrank K U := by have := head.rank; omega
  exact ⟨r,U,w,⟨head,physical,card,wholly,eq5,eq6,⟨P,pn,degreeU,read⟩⟩⟩

#print axioms clock_head_reflect
#print axioms actual_minimum_cyclic_raw_mask_dichotomy

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
