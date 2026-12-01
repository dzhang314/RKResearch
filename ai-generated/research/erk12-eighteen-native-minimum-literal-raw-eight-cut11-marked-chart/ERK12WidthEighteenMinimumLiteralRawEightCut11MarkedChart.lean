module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11FreshGeometry
public import ERK12WidthEighteenMinimumLiteralRawEightEarlierCompensationIdentity

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module CardinalPair ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Actual original marked cut-11 chart. The two fresh pools
differ, one is quiet, and the other has an actual step-two mark.
The already measured third pool is different from both and quiet.
Neither fresh pool is shortened past the first available row 12. -/
structure MinimumLiteralRawEightCut11Marked
    (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (d : Fin 18) (quiet marked : K) : Prop where
  separated : quiet≠marked
  different : quiet≠nodes A d
  freshOff : quiet≠1
  oldOff : nodes A d≠1
  freshMass : originalAllowedBlockMass A b quiet b≠0
  oldMass : originalAllowedBlockMass A b (nodes A d) b≠0
  markedMass : originalAllowedBlockMass A b marked b≠0
  freshTail : originalAllowedClockPool A b quiet⊆originalRawEightFiveNonunitTail
  markedTail : originalAllowedClockPool A b marked⊆originalRawEightFiveNonunitTail
  freshQuiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b quiet w=0
  oldQuiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b (nodes A d) w=0
  actualMark : ∃ w∈primitiveBack A b 2,originalAllowedBlockMass A b marked w≠0

theorem actual_minimum_literal_raw_eight_cut11_marked_chart
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (outside : ¬primitiveBack A b 2≤minimumLiteralAllowedDual A b)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11) :
    ∃ quiet marked : K,MinimumLiteralRawEightCut11Marked A b (ix 2) quiet marked := by
  classical
  let d := ix 2
  let old := nodes A d
  let L := minimumLiteralAllowedDual A b
  let P := primitiveBack A b 3
  let U := L⊔P
  obtain ⟨T,dim,pay⟩ := actual_minimum_literal_raw_eight_cut11_fresh_scores strict ho f6 last axis raw E cut
  have neD : d≠Fin.last 17 := by
    intro eq
    have e := congrArg (fun i : Fin 18=>i.val) eq
    change (ix 2).val=17 at e
    omega
  have dOutside : d∉originalRawEightFiveNonunitTail := by
    intro dIn
    have low := original_raw_eight_five_tail_lower dIn
    change (12:ℕ) ≤ (ix 2).val at low
    omega
  obtain ⟨_,_,off⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have earlier : d≠t := fun eq=>neD (eq.trans (actual_width_eighteen_last_active_eq_last strict ho last))
  have dOff := off d earlier (E.live 2)
  have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
  have oldScore : old∈originalOffUnitSignedScores A b :=
    (grid.2 old).mpr (by simpa only [originalLobattoClockD] using dOff.2)
  have dPool : d∈originalAllowedClockPool A b old :=
    mem_originalAllowedClockPool.mpr ⟨Or.inr (E.live 2),rfl⟩
  have diff (x : K) (hx : x∈T) : x≠old := by
    intro eq
    have five := (pay x hx).2.2.2
    rw [eq] at five
    exact dOutside (five dPool)
  have outsideW : ∃ w : Fin 18→K,w∈primitiveBack A b 2 ∧ w∉L := by
    by_contra none
    apply outside
    intro w hw
    by_contra no
    exact none ⟨w,hw,no⟩
  obtain ⟨w,wTwo,wOut⟩ := outsideW
  have ls : L.map (diag (reflectedClock A))≤L :=
    actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have wd : w∈P := adjointFlag_le_succ (monomialCredit A b) 2 wTwo
  have ld : finrank K L=3 :=
    (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
  have ud : finrank K U≤4 :=
    actual_minimum_literal_raw_eight_step_three_relative_rank strict ho f6 last axis raw
  have shape : L⊔(K ∙ w)=U := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (le_sup_left : L≤U)
        ((Submodule.span_singleton_le_iff_mem ..).mpr ((le_sup_right : P≤U) wd)))
    rw [Submodule.finrank_sup_span_singleton wOut,ld]
    exact ud
  have ifSilent (x : K) (sil : originalAllowedBlockMass A b x w=0) :
      ∀ v∈primitiveBack A b 3,originalAllowedBlockMass A b x v=0 := by
    intro v vP
    have vU : v∈U := (le_sup_right : P≤U) vP
    rw [←shape] at vU
    obtain ⟨l,hl,s,hs,rfl⟩ := Submodule.mem_sup.mp vU
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [original_allowed_block_mass_add,original_allowed_dual_block_mass_zero ls x hl,
      original_allowed_block_mass_smul,sil,mul_zero,add_zero]
  have positive : 0<T.card := by rw [dim]; decide
  obtain ⟨x,xT⟩ := Finset.card_pos.mp positive
  have spare : 0<(T.erase x).card := by rw [Finset.card_erase_of_mem xT,dim]; decide
  obtain ⟨z,zErase⟩ := Finset.card_pos.mp spare
  obtain ⟨zx,zT⟩ := Finset.mem_erase.mp zErase
  have solve (x z : K) (hx : x∈T) (hz : z∈T) (xz : x≠z)
      (quiet : ∀ v∈primitiveBack A b 3,originalAllowedBlockMass A b x v=0) :
      ∃ quiet marked : K,MinimumLiteralRawEightCut11Marked A b d quiet marked := by
    obtain ⟨xOff,xB,_,xTail⟩ := pay x hx
    obtain ⟨zOff,zB,_,zTail⟩ := pay z hz
    have mark : originalAllowedBlockMass A b z w≠0 := by
      intro zero
      exact actual_minimum_literal_raw_eight_cut11_two_fresh_not_both_quiet
        strict ho f6 last axis raw eight E cut xz xOff zOff xB zB xTail zTail quiet (ifSilent z zero)
    have oldQuiet :=
      actual_minimum_literal_raw_eight_other_paid_clock_blocks_zero strict ho f6 last axis raw eight
        wTwo mark old (diff z hz).symm
    exact ⟨x,z,⟨xz,diff x hx,xOff,dOff.1,xB,
      original_allowed_block_weight_ne_zero_of_offunit_score oldScore,zB,
      xTail,zTail,quiet,oldQuiet,⟨w,wTwo,mark⟩⟩⟩
  rcases actual_minimum_literal_raw_eight_two_pools_some_quiet_of_step_two_outside
    strict ho f6 last axis raw eight outside zx with qx|qz
  · exact solve x z xT zT zx.symm qx
  · exact solve z x zT xT zx qz

omit [CharZero K] in
/-- The only nonzero-eligible early read of the third allowed
pool through slot 12 is its genuine edge A[12,11]. -/
theorem original_raw_eight_cut11_third_pool_early_tap
    (strict : ∀ i j,i≤j → A i j=0)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11) :
    (∀ i : Fin 18,i ≤ ix 2 → originalAllowedBlockTap A b (nodes A (ix 2)) i=0) ∧
    originalAllowedBlockTap A b (nodes A (ix 2)) (12:Fin 18)=A (12:Fin 18) (ix 2) := by
  classical
  let d := ix 2
  let old := nodes A d
  let w : Fin 18 := 12
  have cutoff := original_third_measured_allowed_pool_after_event strict E
  have belongs : d∈originalAllowedClockPool A b old :=
    mem_originalAllowedClockPool.mpr ⟨Or.inr (E.live 2),rfl⟩
  refine ⟨fun i hi=>original_allowed_block_tap_zero_before strict (fun j hj=>hi.trans (cutoff j hj)),?_⟩
  change (∑ j : Fin 18,A w j*(if j∈originalAllowedClockPool A b old then 1 else 0))=A w d
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
  · rw [ite_eq_left belongs,mul_one]
  · intro j _ ne
    by_cases jIn : j∈originalAllowedClockPool A b old
    · have dLt : d < j := lt_of_le_of_ne (cutoff j jIn) ne.symm
      have wLE : w ≤ j := by
        change (ix 2).val < j.val at dLt
        change (12:ℕ) ≤ j.val
        omega
      rw [strict _ _ wLE,zero_mul]
    · rw [ite_eq_right jIn,mul_zero]

/-- If the marked cut-11 chart's quiet fresh block does not use
slot 12, its exact compensator comes from the single true early
edge A[12,11], which must be nonzero. If the fresh quiet block
does use slot 12, the four-tail scalar law is not invoked. -/
theorem actual_minimum_literal_raw_eight_cut11_marked_four_tail_compensator
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11)
    {x mark : K} (M : MinimumLiteralRawEightCut11Marked A b (ix 2) x mark)
    (absent : (12:Fin 18)∉originalAllowedClockPool A b x) :
    let w : Fin 18 := 12
    let old := nodes A (ix 2)
    let y := reflectedClock A
    let z := 1-x
    let v := y rawEightReadP
    A w (ix 2)≠0 ∧
      originalAllowedBlockMass A b old b*v*(1-old)^2*((1-old)-z)^2=
      2*A w (ix 2)*(y w-z)*
        (v*b w*y w*(2*y w-z)+(2*v-z)*quadraticSeed A b w) := by
  classical
  let w : Fin 18 := 12
  let d := ix 2
  let old := nodes A d
  let y := reflectedClock A
  let z : K := 1-x
  let v := y rawEightReadP
  let H := quadraticSeed A b
  let η := originalAllowedBlockTap A b old
  let B := originalAllowedBlockMass A b old b
  let F (i : Fin 18) := η i*(y i-z)*(v*b i*y i*(2*y i-z)+(2*v-z)*H i)
  change A w d≠0 ∧ B*v*(1-old)^2*((1-old)-z)^2=
    2*A w d*(y w-z)*(v*b w*y w*(2*y w-z)+(2*v-z)*H w)
  have four := original_raw_eight_five_to_four_tail M.freshTail absent
  let denom := actual_minimum_literal_raw_eight_cut11_nonunit_denominator strict ho f6 last axis raw eight E cut
  have s0 := denom literalRawEightFifthLast18 (by decide) (by decide)
  have r0 := denom rawEightReadR (by decide) (by decide)
  have q0 := denom rawEightReadQ (by decide) (by decide)
  have p0 := denom rawEightReadP (by decide) (by decide)
  have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have prot := actual_minimum_literal_raw_eight_protected_of_alignment strict ho f6 last axis raw eight alignment
  obtain ⟨pair,_,_,_,hR⟩ :=
    actual_minimum_literal_raw_eight_quiet_fresh_pair_shape strict ho f6 last axis raw eight
      M.freshOff M.freshMass four M.freshQuiet
  have rTap := (original_raw_eight_quiet_five_pool_necessary strict prot.terminal prot.terminalH
    r0 q0 p0 M.freshOff M.freshMass four M.freshQuiet).2.1
  have identity := original_raw_eight_earlier_compensation_identity strict prot.terminal prot.terminalH
    s0 r0 q0 p0 M.freshMass M.oldMass pair rTap hR M.freshQuiet M.oldQuiet
  change B*v*(1-old)^2*((1-old)-z)^2=2*∑ i∈originalRawEightEarlySlots,F i at identity
  obtain ⟨before,atW⟩ := original_raw_eight_cut11_third_pool_early_tap strict E cut
  have sum : (∑ i∈originalRawEightEarlySlots,F i)=F w := by
    apply Finset.sum_eq_single_of_mem w (by decide)
    intro i hi different
    have hi' : i ≤ literalRawEightSixthLast18 := Finset.mem_Iic.mp
      (show i∈Finset.Iic literalRawEightSixthLast18 from hi)
    have upper : i.val≤12 := hi'
    have ine : i.val≠12 := fun eq=>different (Fin.ext eq)
    have pre : i ≤ ix 2 := by
      change i.val≤(ix 2).val
      omega
    change η i*(y i-z)*(v*b i*y i*(2*y i-z)+(2*v-z)*H i)=0
    rw [show η i=0 from before i pre,zero_mul,zero_mul]
  rw [sum,show F w=A w d*(y w-z)*(v*b w*y w*(2*y w-z)+(2*v-z)*H w) by
    dsimp only [F,η]
    rw [atW]] at identity
  have a0 : 1-old≠0 := sub_ne_zero.mpr M.oldOff.symm
  have xdiff : (1-old)-z≠0 := by
    intro eq
    have same := sub_eq_zero.mp eq
    change (1:K)-old=1-x at same
    exact M.different (by simpa only [sub_sub_cancel] using congrArg (fun k : K=>1-k) same.symm)
  have vp : v≠0 := (mul_ne_zero_iff.mp p0).2
  have nonzero : B*v*(1-old)^2*((1-old)-z)^2≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero M.oldMass vp) (pow_ne_zero _ a0)) (pow_ne_zero _ xdiff)
  have tap : A w d≠0 := by
    intro clear
    rw [clear,zero_mul,zero_mul,mul_zero] at identity
    exact nonzero identity
  exact ⟨tap,by rw [identity]; simp only [mul_assoc]⟩

#print axioms actual_minimum_literal_raw_eight_cut11_marked_chart
#print axioms original_raw_eight_cut11_third_pool_early_tap
#print axioms actual_minimum_literal_raw_eight_cut11_marked_four_tail_compensator

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
