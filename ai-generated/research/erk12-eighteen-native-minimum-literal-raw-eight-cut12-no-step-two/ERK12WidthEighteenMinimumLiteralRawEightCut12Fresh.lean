module
public import ERK12WidthEighteenMinimumLiteralRawEightCut13Census
public import ERK12WidthEighteenMinimumLiteralRawEightFiveTailTransport

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse CardinalPair ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Two distinct new blocks which each need a row earlier than the
last pair must use s and r separately. Their original masks are
not shortened by erasing any allowed member. -/
theorem original_raw_eight_fresh_blocks_need_s_and_r
    (T : Finset K) (dim : T.card=2)
    (tail : ∀ x∈T,originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail)
    (cannotPair : ∀ x∈T,¬originalAllowedClockPool A b x⊆originalRawEightLastPair) :
    ∃ x∈T,∃ z∈T,x≠z ∧
      literalRawEightFifthLast18∈originalAllowedClockPool A b x ∧
      literalRawEightFourthLast18∈originalAllowedClockPool A b z ∧
      originalAllowedClockPool A b z⊆originalRawEightOffTerminalTail := by
  classical
  let s := literalRawEightFifthLast18
  let r := literalRawEightFourthLast18
  have two : 0<T.card := by rw [dim]; decide
  obtain ⟨x,hx⟩ := Finset.card_pos.mp two
  have one : 0<(T.erase x).card := by rw [Finset.card_erase_of_mem hx,dim]; decide
  obtain ⟨z,zErase⟩ := Finset.card_pos.mp one
  obtain ⟨zx,hz⟩ := Finset.mem_erase.mp zErase
  have use (a : K) (ha : a∈T) :
      s∈originalAllowedClockPool A b a ∨ r∈originalAllowedClockPool A b a := by
    by_contra no
    apply cannotPair a ha
    intro i hi
    have late := tail a ha hi
    change i∈insert s (insert r originalRawEightLastPair) at late
    rcases Finset.mem_insert.mp late with eq|rest
    · subst i
      exact False.elim (no (Or.inl hi))
    · rcases Finset.mem_insert.mp rest with eq|pair
      · subst i
        exact False.elim (no (Or.inr hi))
      · exact pair
  have place (x z : K) (hx : x∈T) (hz : z∈T) (dx : x≠z)
      (xs : s∈originalAllowedClockPool A b x) (zr : r∈originalAllowedClockPool A b z) :
      ∃ a∈T,∃ c∈T,a≠c ∧ s∈originalAllowedClockPool A b a ∧
        r∈originalAllowedClockPool A b c ∧
        originalAllowedClockPool A b c⊆originalRawEightOffTerminalTail := by
    refine ⟨x,hx,z,hz,dx,xs,zr,?_⟩
    intro i hi
    have late := tail z hz hi
    change i∈insert s originalRawEightOffTerminalTail at late
    rcases Finset.mem_insert.mp late with eq|rest
    · subst i
      exact False.elim (dx ((mem_originalAllowedClockPool.mp xs).2.symm.trans
        (mem_originalAllowedClockPool.mp hi).2))
    · exact rest
  rcases use x hx with xs|xr <;> rcases use z hz with zs|zr
  · exact False.elim (zx ((mem_originalAllowedClockPool.mp zs).2.symm.trans
      (mem_originalAllowedClockPool.mp xs).2))
  · exact place x z hx hz zx.symm xs zr
  · exact place z x hz hx zx zs xr
  · exact False.elim (zx ((mem_originalAllowedClockPool.mp zr).2.symm.trans
      (mem_originalAllowedClockPool.mp xr).2))

variable [CharZero K]

/-- The actual literal cut at Fin index 12 leaves exactly two
fresh nonunit scores. Each is fully confined to the four
original later nonunit rows, and its aggregate signed b is
nonzero. The early cutoff includes the possibly raw origin. -/
theorem actual_minimum_literal_raw_eight_cut12_fresh_scores
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix)
    (cut : (ix 2).val=12) :
    ∃ T : Finset K,T.card=2 ∧ ∀ x∈T,
      x≠1 ∧ originalAllowedBlockMass A b x b≠0 ∧
      (originalAllowedClockPool A b x).Nonempty ∧
      originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail := by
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
  have choice : j.val=13 ∨ j.val=14 ∨ j.val=15 ∨ j.val=16 := by have := j.isLt; omega
  rcases choice with e | e | e | e
  · rw [show j=literalRawEightFifthLast18 from Fin.ext e] <;> decide
  · rw [show j=literalRawEightFourthLast18 from Fin.ext e]
    decide
  · rw [show j=literalRawEightThirdLast18 from Fin.ext e]
    decide
  · rw [show j=penultimate18 from Fin.ext e]
    decide

#print axioms original_raw_eight_fresh_blocks_need_s_and_r
#print axioms actual_minimum_literal_raw_eight_cut12_fresh_scores

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
