module
public import ERK12WidthEighteenMinimumLiteralRawEightQuietFivePool
public import ERK12RawEightLobattoScaleTwo

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A completely quiet original off-unit pool in the four
nonterminal late rows must be precisely the repeated fresh
clock at s=13 and r=14. The last pair has different clocks,
and the original quadratic row at r is nonzero. This does
not trim any older allowed block or assert an exclusion. -/
theorem actual_minimum_literal_raw_eight_quiet_fresh_pair_shape
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {x : K} (off : x≠1) (B : originalAllowedBlockMass A b x b≠0)
    (late : originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail)
    (quiet : ∀ w∈primitiveBack A b 3,originalAllowedBlockMass A b x w=0) :
    originalAllowedClockPool A b x={literalRawEightFifthLast18,rawEightReadR} ∧
      nodes A literalRawEightFifthLast18=x ∧ nodes A rawEightReadR=x ∧
      nodes A rawEightReadQ≠nodes A rawEightReadP ∧ quadraticSeed A b rawEightReadR≠0 := by
  classical
  let s := literalRawEightFifthLast18
  let r := rawEightReadR
  let q := rawEightReadQ
  let p := rawEightReadP
  let y := reflectedClock A
  have alignment := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have prot := actual_minimum_literal_raw_eight_protected_of_alignment strict ho f6 last axis raw eight alignment
  obtain ⟨_,_,_,_,lastLive⟩ :=
    actual_minimum_literal_entirely_raw_eight_timing_band strict ho f6 last axis raw eight
  obtain ⟨_,_,other⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have path (i : Fin 18) (after : (14:ℕ) ≤ i.val) (ne : i≠Fin.last 17) :
      b i*y i≠0 ∧ (nodes A i=0 ∨ originalLobattoClockD (nodes A i)=0) := by
    have live := lastLive i after
    have lt : i≠t := fun eq=>ne (eq.trans prot.lastPhysical)
    have pay := other i lt live
    exact ⟨mul_ne_zero live (sub_ne_zero.mpr pay.1.symm),
      by simpa only [originalLobattoClockD] using pay.2⟩
  obtain ⟨r0,rModel⟩ := path r (by decide) (by decide)
  obtain ⟨q0,qModel⟩ := path q (by decide) (by decide)
  obtain ⟨p0,pModel⟩ := path p (by decide) (by decide)
  obtain ⟨rClock,rTap,qOff,pEdge,pairEdge,hEdge⟩ :=
    original_raw_eight_quiet_five_pool_necessary strict prot.terminal prot.terminalH r0 q0 p0 off B late quiet
  have c0 : nodes A (0:Fin 18)=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have x0 : x≠0 := by
    intro e
    have m : (0:Fin 18)∈originalAllowedClockPool A b x :=
      mem_originalAllowedClockPool.mpr ⟨Or.inl rfl,c0.trans e.symm⟩
    exact (by decide : (0:Fin 18)∉originalRawEightFourNonunitTail) (late m)
  have root : originalLobattoClockD x=0 := by
    rw [rClock] at rModel
    exact rModel.resolve_left x0
  have reflectedRoot : originalLobattoClockD (1-x)=0 := by
    rw [raw_eight_lobatto_reflection_neg,root,neg_zero]
  have donor (i : Fin 18) (hx : nodes A i=0 ∨ originalLobattoClockD (nodes A i)=0) :
      y i=1 ∨ originalLobattoClockD (y i)=0 := by
    rcases hx with zero|model
    · apply Or.inl
      change (1:K)-nodes A i=1
      rw [zero,sub_zero]
    · apply Or.inr
      change originalLobattoClockD (1-nodes A i)=0
      rw [raw_eight_lobatto_reflection_neg,model,neg_zero]
  have notQScale := raw_eight_lobatto_quiet_new_scale_two reflectedRoot (donor q qModel)
  have notPScale := raw_eight_lobatto_quiet_new_scale_two reflectedRoot (donor p pModel)
  have pOff : y p≠1-x := fun same=>notQScale (pEdge same)
  have distinct : nodes A q≠nodes A p := by
    intro same
    have ep : y q=y p := by
      change (1:K)-nodes A q=1-nodes A p
      rw [same]
    exact notPScale (pairEdge ep)
  have reflect (i : Fin 18) (e : nodes A i=x) : y i=1-x := by
    change (1:K)-nodes A i=1-x
    rw [e]
  have qNot : q∉originalAllowedClockPool A b x := fun atQ=>qOff (reflect q (mem_originalAllowedClockPool.mp atQ).2)
  have pNot : p∉originalAllowedClockPool A b x := fun atP=>pOff (reflect p (mem_originalAllowedClockPool.mp atP).2)
  have rIn : r∈originalAllowedClockPool A b x :=
    mem_originalAllowedClockPool.mpr ⟨Or.inr (mul_ne_zero_iff.mp r0).1,rClock⟩
  have sIn : s∈originalAllowedClockPool A b x := by
    by_contra no
    have small : originalAllowedClockPool A b x⊆originalRawEightOffTerminalTail := by
      intro i hi
      have atTail := late hi
      change i∈insert s originalRawEightOffTerminalTail at atTail
      rcases Finset.mem_insert.mp atTail with hs|tail
      · subst i
        exact False.elim (no hi)
      · exact tail
    exact rTap (original_raw_eight_fourthlast_tap_zero strict small)
  have entire : originalAllowedClockPool A b x={s,r} := by
    ext i
    constructor
    · intro io
      have atTail := late io
      change i∈({s,r,q,p}:Finset (Fin 18)) at atTail
      simp only [Finset.mem_insert,Finset.mem_singleton] at atTail ⊢
      rcases atTail with hs|hr|hq|hp
      · exact Or.inl hs
      · exact Or.inr hr
      · subst i
        exact False.elim (qNot io)
      · subst i
        exact False.elim (pNot io)
    · intro ip
      simp only [Finset.mem_insert,Finset.mem_singleton] at ip
      rcases ip with rfl|rfl
      · exact sIn
      · exact rIn
  exact ⟨entire,(mem_originalAllowedClockPool.mp sIn).2,rClock,distinct,fun eq=>notQScale (hEdge eq)⟩

#print axioms actual_minimum_literal_raw_eight_quiet_fresh_pair_shape

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
