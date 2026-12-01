module
public import ERK12WidthEighteenMinimumThreeUnitReverseAxis
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

/-- The last four positions of six physically ordered stage
indices are actual members and each has at most three successors
within that original six. This is not a numerical clock sorting. -/
theorem last_four_of_six_physical_sites (S : Finset (Fin 18)) (six : S.card=6) :
    ∃ T : Finset (Fin 18),T⊆S ∧ T.card=4 ∧
      ∀ i∈T,(S.filter (i< ·)).card≤ 3 := by
  let e := S.orderEmbOfFin six
  let R := Finset.Ici (2:Fin 6)
  let T := R.map e.toEmbedding
  refine ⟨T,?_,?_,?_⟩
  · intro i has
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp has
    exact Finset.orderEmbOfFin_mem S six j
  · change (R.map e.toEmbedding).card=4
    rw [Finset.card_map,show R=Finset.Ici (2:Fin 6) from rfl,Fin.card_Ici]
    decide
  · intro i has
    obtain ⟨k,kr,rfl⟩ := Finset.mem_map.mp has
    have same : S.filter (e k< ·) = (Finset.Ioi k).map e.toEmbedding := by
      ext j
      constructor
      · intro jh
        obtain ⟨jS,after⟩ := Finset.mem_filter.mp jh
        have inRange : j∈Set.range e := by
          change j∈Set.range (S.orderEmbOfFin six)
          rw [Finset.range_orderEmbOfFin]
          exact jS
        obtain ⟨l,rfl⟩ := inRange
        exact Finset.mem_map.mpr ⟨l,Finset.mem_Ioi.mpr (e.strictMono.lt_iff_lt.mp after),rfl⟩
      · intro jh
        obtain ⟨l,ll,rfl⟩ := Finset.mem_map.mp jh
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S six l,e.strictMono (Finset.mem_Ioi.mp ll)⟩
    change (S.filter (e k< ·)).card≤ 3
    rw [same,Finset.card_map,Fin.card_Ioi]
    have start : 2≤ k.val := (Finset.mem_Ici.mp kr : (2:Fin 6)≤ k)
    omega

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- Four distinct actual living off-unit h-marks in the three-unit
chart from the separately stated real scalar interval law. -/
theorem actual_minimum_three_unit_four_offunit_marks_of_law
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3)
    (law : ReflectedLobattoOmittedPrimitiveLaw K) :
    ∃ T : Finset K,4≤ T.card ∧
      ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧ reflectedClock A i=a := by
  let S := minimumLivingOffUnit A b
  obtain ⟨_,_,six,rawInj⟩ := actual_minimum_three_unit_six_offunit_sites strict ho f6 last D F three
  obtain ⟨T,sub,four,next⟩ := last_four_of_six_physical_sites S six
  have inj : Set.InjOn (reflectedClock A) T := by
    intro i iT j jT e
    apply rawInj (sub iT) (sub jT)
    change (1:K)-nodes A i=1-nodes A j at e
    calc
      nodes A i=1-(1-nodes A i) := (sub_sub_cancel _ _).symm
      _=1-(1-nodes A j) := by rw [e]
      _=nodes A j := sub_sub_cancel _ _
  refine ⟨T.image (reflectedClock A),?_,?_⟩
  · rw [Finset.card_image_of_injOn inj,four]
  · intro a aT
    obtain ⟨i,iT,value⟩ := Finset.mem_image.mp aT
    obtain ⟨alive,off⟩ := (minimum_mem_living_off_unit i).mp (sub iT)
    have active := actual_minimum_three_unit_last_four_offunit_active_of_law strict ho f6 last D F three
      law (sub iT) (next i iT)
    exact ⟨i,alive,off,active,value⟩

#print axioms last_four_of_six_physical_sites
#print axioms actual_minimum_three_unit_four_offunit_marks_of_law

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
