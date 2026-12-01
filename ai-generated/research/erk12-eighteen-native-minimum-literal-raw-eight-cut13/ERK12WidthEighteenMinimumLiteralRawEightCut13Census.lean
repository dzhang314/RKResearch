module
public import ERK12WidthEighteenMinimumLiteralRawEightFourTailMass

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse CardinalPair ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem original_eq_one_minus_iff_reflected {i : Fin 18} {a : K} :
    nodes A i=1-a ↔ reflectedClock A i=a := by
  change nodes A i=1-a ↔ (1:K)-nodes A i=a
  constructor
  · intro eq
    rw [eq,sub_sub_cancel]
  · intro eq
    have := congrArg (fun x : K=>1-x) eq
    simpa only [sub_sub_cancel] using this

/-- A nonzero effective score pays the nonzero original signed
weight of the complete allowed block, even with raw physical origin.
Omitted coordinates have zero b, not an assumed positive weight. -/
theorem original_allowed_block_weight_ne_zero_of_offunit_score {x : K}
    (score : x∈originalOffUnitSignedScores A b) :
    originalAllowedBlockMass A b x b≠0 := by
  classical
  change x∈(effectiveReflectedScores (reflectedClock A) b).image (fun a=>1-a) at score
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp score
  have charge := (mem_effectiveReflectedScores.mp ha).2
  have equal : originalAllowedBlockMass A b (1-a) b=clockCharge 1 (reflectedClock A) b a := by
    let S := originalAllowedClockPool A b (1-a)
    let v := clockPart (reflectedClock A) a b
    change (∑ i∈S,b i)=row (1:Fin 18→K) v
    simp only [row_apply,dotProduct,Pi.one_apply,one_mul]
    calc
      _=∑ i∈S,v i := by
        apply Finset.sum_congr rfl
        intro i hi
        have e := original_eq_one_minus_iff_reflected.mp (mem_originalAllowedClockPool.mp hi).2
        change b i=(if reflectedClock A i=a then b i else 0)
        rw [ite_eq_left e]
      _=_ := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ oi
        by_cases same : reflectedClock A i=a
        · have zero : b i=0 := by
            by_contra live
            exact oi (mem_originalAllowedClockPool.mpr
              ⟨Or.inr live,original_eq_one_minus_iff_reflected.mpr same⟩)
          change (if reflectedClock A i=a then b i else 0)=0
          rw [ite_eq_left same,zero]
        · change (if reflectedClock A i=a then b i else 0)=0
          rw [ite_eq_right same]
  rwa [equal]

/-- Two fresh clock pools exhaust the penultimate pair if r spent
its slot on an old clock. Otherwise it opens one block and the
entire second fresh block lies in the actual final pair. -/
theorem original_raw_eight_two_fresh_late_pools_split
    (T : Finset K) (dim : T.card=2)
    (realized : ∀ x∈T,(originalAllowedClockPool A b x).Nonempty)
    (tails : ∀ x∈T,originalAllowedClockPool A b x⊆originalRawEightOffTerminalTail) :
    (OriginalAllowedClockSingleton A b penultimate18 ∧
      OriginalAllowedClockSingleton A b literalRawEightThirdLast18) ∨
    (nodes A literalRawEightFourthLast18∈T ∧
      ∃ a∈T,a≠nodes A literalRawEightFourthLast18 ∧
        originalAllowedClockPool A b a⊆originalRawEightLastPair) := by
  classical
  let r := literalRawEightFourthLast18
  let P := originalRawEightLastPair
  by_cases fresh : nodes A r∈T
  · apply Or.inr
    refine ⟨fresh,?_⟩
    have positive : 0<(T.erase (nodes A r)).card := by rw [Finset.card_erase_of_mem fresh,dim]; decide
    obtain ⟨a,ha⟩ := Finset.card_pos.mp positive
    have da := (Finset.mem_erase.mp ha).1
    have aT := (Finset.mem_erase.mp ha).2
    refine ⟨a,aT,da,?_⟩
    intro i hi
    have late := tails a aT hi
    change i∈insert r P at late
    rcases Finset.mem_insert.mp late with eq | pair
    · subst i
      exact False.elim (da (mem_originalAllowedClockPool.mp hi).2.symm)
    · exact pair
  · apply Or.inl
    have only : ∀ x∈T,originalAllowedClockPool A b x⊆P := by
      intro x hx i io
      have late := tails x hx io
      change i∈insert r P at late
      rcases Finset.mem_insert.mp late with eq | pair
      · subst i
        have same := (mem_originalAllowedClockPool.mp io).2
        exact False.elim (fresh (same.symm ▸ hx))
      · exact pair
    have sub : T⊆P.image (nodes A) := by
      intro x hx
      obtain ⟨i,hi⟩ := realized x hx
      exact Finset.mem_image.mpr ⟨i,only x hx hi,(mem_originalAllowedClockPool.mp hi).2⟩
    have dP : P.card=2 := by decide
    have low := Finset.card_le_card sub
    have hi : (P.image (nodes A)).card≤P.card := Finset.card_image_le
    have eq : T=P.image (nodes A) := Finset.eq_of_subset_of_card_le sub (by omega)
    have cardEq : (P.image (nodes A)).card=P.card := by omega
    have inj := Finset.injOn_of_card_image_eq cardEq
    have single (i : Fin 18) (ip : i∈P) : OriginalAllowedClockSingleton A b i := by
      intro j allowed agrees
      have iT : nodes A i∈T := by rw [eq]; exact Finset.mem_image_of_mem _ ip
      have jp : j∈P := only _ iT (mem_originalAllowedClockPool.mpr ⟨allowed,agrees⟩)
      exact inj jp ip agrees
    exact ⟨single _ (by decide),single _ (by decide)⟩

variable [CharZero K]

/-- The actual literal cut at Fin index 13 leaves exactly two
fresh nonunit scores. Each is fully confined to the three
original later nonunit rows, and its aggregate signed b is
nonzero. The early cutoff includes the possibly raw origin. -/
theorem actual_minimum_literal_raw_eight_cut13_fresh_scores
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix)
    (cut : (ix 2).val=13) :
    ∃ T : Finset K,T.card=2 ∧ ∀ x∈T,
      x≠1 ∧ originalAllowedBlockMass A b x b≠0 ∧
      (originalAllowedClockPool A b x).Nonempty ∧
      originalAllowedClockPool A b x⊆originalRawEightOffTerminalTail := by
  classical
  let B := (Finset.univ : Finset (Fin 3)).image (fun q=>nodes A (ix q))
  let F := insert (0:K) B
  let S := insert (1:K) (originalOffUnitSignedScores A b)
  let T := (S\F).erase 1
  have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
  have terminal := actual_width_eighteen_last_active_eq_last strict ho last
  obtain ⟨unit,_,other⟩ :=
    actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have finalUnit : nodes A (Fin.last 17)=1 := by
    rw [←terminal]
    exact unit
  have earlyInside (q : Fin 3) : ix q≠t := by
    intro e
    have le := E.beforeThird q
    change (ix q).val≤(ix 2).val at le
    rw [e,terminal,cut] at le
    have n : (Fin.last 17).val=17 := rfl
    omega
  have orig (q : Fin 3) : nodes A (ix q)∈originalOffUnitSignedScores A b :=
    (grid.2 _).mpr (by simpa [originalLobattoClockD] using (other _ (earlyInside q) (E.live q)).2)
  have c0 : nodes A (0:Fin 18)=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have zeroB : (0:K)∉B := by
    intro z
    obtain ⟨q,_,eq⟩ := Finset.mem_image.mp z
    exact E.nonzero q eq
  have dB : B.card=3 := by
    change ((Finset.univ : Finset (Fin 3)).image (fun q=>nodes A (ix q))).card=3
    rw [Finset.card_image_of_injective _ E.separate] <;> simp
  have dF : F.card=4 := by
    change (insert (0:K) B).card=4
    rw [Finset.card_insert_of_notMem zeroB,dB]
  have dS : S.card=7 := by
    change (insert (1:K) (originalOffUnitSignedScores A b)).card=7
    rw [Finset.card_insert_of_notMem one_not_original_offunit_signed_scores,grid.1]
  have sub : F⊆S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_of_mem ((grid.2 0).mpr (Or.inl rfl))
    · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_insert_of_mem (orig q)
  have noUnitEarly : (1:K)∉F := by
    intro eq
    rcases Finset.mem_insert.mp eq with oneZero | present
    · exact one_ne_zero oneZero
    · obtain ⟨q,_,read⟩ := Finset.mem_image.mp present
      exact (other _ (earlyInside q) (E.live q)).1 read
  have newUnit : (1:K)∈S\F := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,noUnitEarly⟩
  have rawScore (x : K) (hx : x∈T) : x∈originalOffUnitSignedScores A b := by
    obtain ⟨notOne,inDiff⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (Finset.mem_sdiff.mp inDiff).1).resolve_left notOne
  have read (q : Fin 3) : nodes A (ix q)∈F :=
    Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩))
  have prefixes (i : Fin 18) (pre : i ≤ ix 2) (allowed : i=0 ∨ b i≠0) :
      nodes A i∈F := by
    rcases allowed with origin | live
    · rw [origin,c0]
      exact Finset.mem_insert_self _ _
    · by_cases eq : i=ix 2
      · rw [eq]
        exact read 2
      · rcases E.paidPrefix i (lt_of_le_of_ne pre eq) live with z | m | n
        · rw [z]
          exact Finset.mem_insert_self _ _
        · rw [m]
          exact read 0
        · rw [n]
          exact read 1
  have dT : T.card=2 := by
    change ((S\F).erase (1:K)).card=2
    rw [Finset.card_erase_of_mem newUnit,Finset.card_sdiff_of_subset sub,dS,dF]
  refine ⟨T,dT,?_⟩
  intro x hx
  have xOff := (Finset.mem_erase.mp hx).1
  have xEarly := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2).2
  have pay := original_allowed_block_weight_ne_zero_of_offunit_score (rawScore x hx)
  obtain ⟨i,live,atX⟩ := original_offunit_signed_score_living_witness (rawScore x hx)
  refine ⟨xOff,pay,⟨i,mem_originalAllowedClockPool.mpr ⟨Or.inr live,atX⟩⟩,?_⟩
  intro j hj
  obtain ⟨allowed,jRead⟩ := mem_originalAllowedClockPool.mp hj
  have later : ix 2 < j := by
    by_contra notLater
    apply xEarly
    rw [←jRead]
    exact prefixes j (le_of_not_gt notLater) allowed
  have neT : j≠Fin.last 17 := by
    intro eq
    apply xOff
    rw [eq,finalUnit] at jRead
    exact jRead.symm
  have ne17 : j.val≠17 := fun e=>neT (Fin.ext e)
  change (ix 2).val < j.val at later
  have choice : j.val=14 ∨ j.val=15 ∨ j.val=16 := by have := j.isLt; omega
  rcases choice with e | e | e
  · rw [show j=literalRawEightFourthLast18 from Fin.ext e]
    decide
  · rw [show j=literalRawEightThirdLast18 from Fin.ext e]
    decide
  · rw [show j=penultimate18 from Fin.ext e]
    decide

#print axioms original_allowed_block_weight_ne_zero_of_offunit_score
#print axioms original_raw_eight_two_fresh_late_pools_split
#print axioms actual_minimum_literal_raw_eight_cut13_fresh_scores

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
