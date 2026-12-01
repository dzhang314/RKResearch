module
public import ERK12WidthEighteenMinimumLiteralRawEightCut12
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse CardinalPair ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The five actual nonterminal slots strictly after an
original third measured row at physical index 11. -/
def originalRawEightFiveNonunitTail : Finset (Fin 18) :=
  insert (12:Fin 18) originalRawEightFourNonunitTail

/-- Exactly the origin and the three measured living rows
are original allowed rows through cut 11. There are no
extra allowed prefix rows, and every actual zero weight is
strictly before the third. -/
theorem actual_minimum_literal_raw_eight_cut11_prefix_exact
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11) :
    (∀ i : Fin 18,i ≤ ix 2 →
      (i=0 ∨ b i≠0 ↔ i∈({0,ix 0,ix 1,ix 2}:Finset (Fin 18)))) ∧
      (∀ i : Fin 18,ix 2 ≤ i → b i≠0) := by
  classical
  let R := (physicalZeroSites b).erase 0
  let T := Finset.Iic (ix 2)
  let U := T.filter (fun i=>i=0 ∨ b i≠0)
  let D : Finset (Fin 18) := {0,ix 0,ix 1,ix 2}
  have rawEarlier := actual_entirely_raw_eight_all_zeros_before_third strict ho raw E eight
  have c0 : nodes A (0:Fin 18)=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have nonOrigin (q : Fin 3) : (0:Fin 18)≠ix q := by
    intro e
    exact E.nonzero q ((congrArg (nodes A) e).symm.trans c0)
  have separated (q j : Fin 3) (ne : q≠j) : ix q≠ix j :=
    fun e=>ne (E.separate (congrArg (nodes A) e))
  have rawMem (i : Fin 18) : i∈R ↔ i≠0 ∧ b i=0 := by
    simp only [R,Finset.mem_erase,mem_physicalZeroSites]
  have allowMem (i : Fin 18) : i∈U ↔ i ≤ ix 2 ∧ (i=0 ∨ b i≠0) := by
    simp only [U,T,Finset.mem_filter,Finset.mem_Iic]
  have dis : Disjoint R U := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    obtain ⟨origin,zero⟩ := (rawMem i).mp hi
    exact ((allowMem i).mp hu).2.elim origin (fun nz=>nz zero)
  have union : R∪U=T := by
    ext i
    constructor
    · intro present
      apply Finset.mem_Iic.mpr
      rcases Finset.mem_union.mp present with r|u
      · exact (rawEarlier i ((rawMem i).mp r).2).le
      · exact ((allowMem i).mp u).1
    · intro present
      by_cases allowed : i=0 ∨ b i≠0
      · exact Finset.mem_union.mpr (Or.inr ((allowMem i).mpr ⟨Finset.mem_Iic.mp present,allowed⟩))
      · have o : i≠0 := fun e=>allowed (Or.inl e)
        have bz : b i=0 := by by_contra nz; exact allowed (Or.inr nz)
        exact Finset.mem_union.mpr (Or.inl ((rawMem i).mpr ⟨o,bz⟩))
  have nT : T.card=12 := by
    change (Finset.Iic (ix 2)).card=12
    rw [Fin.card_Iic,cut]
  have nU : U.card=4 := by
    have e := Finset.card_union_of_disjoint dis
    rw [union,nT,show R.card=8 from eight] at e
    omega
  have nD : D.card=4 := by
    have z : (0:Fin 18)∉({ix 0,ix 1,ix 2}:Finset (Fin 18)) := by simp [nonOrigin]
    have first : ix 0∉({ix 1,ix 2}:Finset (Fin 18)) := by
      simp [separated 0 1 (by decide),separated 0 2 (by decide)]
    have second : ix 1∉({ix 2}:Finset (Fin 18)) := by simp [separated 1 2 (by decide)]
    change ({0,ix 0,ix 1,ix 2}:Finset (Fin 18)).card=4
    rw [Finset.card_insert_of_notMem z,Finset.card_insert_of_notMem first,
      Finset.card_insert_of_notMem second,Finset.card_singleton]
  have sub : D⊆U := by
    intro i hi
    change i∈({0,ix 0,ix 1,ix 2}:Finset (Fin 18)) at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact (allowMem _).mpr ⟨Fin.zero_le _,Or.inl rfl⟩
    · exact (allowMem _).mpr ⟨E.beforeThird 0,Or.inr (E.live 0)⟩
    · exact (allowMem _).mpr ⟨E.beforeThird 1,Or.inr (E.live 1)⟩
    · exact (allowMem _).mpr ⟨le_rfl,Or.inr (E.live 2)⟩
  have eq : D=U := Finset.eq_of_subset_of_card_le sub (by rw [nD,nU])
  constructor
  · intro i atMost
    change (i=0 ∨ b i≠0 ↔ i∈D)
    rw [eq,allowMem]
    exact ⟨fun h=>⟨atMost,h⟩,fun h=>h.2⟩
  · exact fun i h bz=>(not_lt_of_ge h) (rawEarlier i bz)

/-- The actual literal cut at Fin index 11 leaves exactly two
fresh nonunit scores. Their complete allowed pools are in
the five later nonunit rows. Physical origin is treated as
an allowed early member even if its own b vanishes. -/
theorem actual_minimum_literal_raw_eight_cut11_fresh_scores
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix)
    (cut : (ix 2).val=11) :
    ∃ T : Finset K,T.card=2 ∧ ∀ x∈T,
      x≠1 ∧ originalAllowedBlockMass A b x b≠0 ∧
      (originalAllowedClockPool A b x).Nonempty ∧
      originalAllowedClockPool A b x⊆originalRawEightFiveNonunitTail := by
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
  have choice : j.val=12 ∨ j.val=13 ∨ j.val=14 ∨ j.val=15 ∨ j.val=16 := by have := j.isLt; omega
  rcases choice with e | e | e | e | e
  · rw [show j=(12:Fin 18) from Fin.ext e] <;> decide
  · rw [show j=literalRawEightFifthLast18 from Fin.ext e] <;> decide
  · rw [show j=literalRawEightFourthLast18 from Fin.ext e]
    decide
  · rw [show j=literalRawEightThirdLast18 from Fin.ext e]
    decide
  · rw [show j=penultimate18 from Fin.ext e]
    decide

#print axioms actual_minimum_literal_raw_eight_cut11_prefix_exact
#print axioms actual_minimum_literal_raw_eight_cut11_fresh_scores

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
