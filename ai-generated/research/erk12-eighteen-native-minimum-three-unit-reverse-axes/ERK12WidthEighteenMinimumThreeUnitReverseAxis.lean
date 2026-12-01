module
public import ERK12WidthEighteenMinimumThreeUnitLobattoGrid
public import RKCert.ReviewedNative.ReverseClockGain

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock CardinalPair
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

def ReflectedLobattoOmittedPrimitiveLaw (K : Type*) [Field K] : Prop :=
  ∀ (T : Finset K) (x : K), T.card≤ 3 →
    (∀ a∈T,a=1∨originalLobattoClockD a=0) →
    (x=1∨originalLobattoClockD x=0) → x∉T →
    (primitive (X*nodalHull T)).eval x≠0

def minimumOffUnitLivingSuccessors (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→ K)
    (i : Fin 18) : Finset (Fin 18) := (minimumLivingOffUnit A b).filter (i< ·)

/-- The literal h-silent living nonunit coordinate is a real
original E6 input, whether or not it lies in the final six. -/
theorem actual_minimum_silent_nonunit_axis_tree_six {t i : Fin 18}
    (F : MinimumDelayedVisibleGrowth A b t) (silent : quadraticSeed A b i=0)
    (nonunit : nodes A i≠1) : coordinate (K:=K) i∈treeSpace A 6 := by
  rw [←annih_annih (treeSpace A 6),F.annihSplit]
  apply mem_annih.mpr
  intro q hq
  obtain ⟨H,hH,L,hL,rfl⟩ := Submodule.mem_sup.mp hq
  rw [row_apply,dotProduct_comm,←row_apply,row_coordinate,Pi.add_apply,F.weightedUnit L hL i nonunit]
  obtain ⟨Q,_,rfl⟩ := mem_weightedBand.mp hH
  rw [weightedEval_apply,silent,mul_zero,add_zero]

theorem actual_minimum_three_unit_reflected_score
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3)
    {i : Fin 18} (inside : i∈minimumLivingOffUnit A b) :
    reflectedClock A i=1∨originalLobattoClockD (reflectedClock A i)=0 := by
  by_cases origin : i=0
  · left
    change (1:K)-nodes A i=1
    rw [origin,minimum_strict_origin_clock_zero strict,sub_zero]
  · right
    have ra := (actual_minimum_three_unit_lobatto_grid strict ho f6 last D F three).1 i inside origin
    change originalLobattoClockD ((1:K)-nodes A i)=0
    rw [fixed_lobatto_five_reflect,ra,neg_zero]

/-- Each of the last four actual off-unit living rows must be
h-active, provided the independently checked reflected primitive
law. The right-cut payment costs exactly 6+4+2=12 at the maximum,
and no reverse rooted order or fictitious scalar clock is used. -/
theorem actual_minimum_three_unit_last_four_offunit_active_of_law
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3)
    (law : ReflectedLobattoOmittedPrimitiveLaw K)
    {i : Fin 18} (inside : i∈minimumLivingOffUnit A b)
    (few : (minimumOffUnitLivingSuccessors A b i).card≤ 3) :
    quadraticSeed A b i≠0 := by
  intro silent
  let S := minimumLivingOffUnit A b
  let y := reflectedClock A
  let T := (minimumOffUnitLivingSuccessors A b i).image y
  let Q := nodalHull T
  let P : K[X] := X*Q
  obtain ⟨bi,cn⟩ := (minimum_mem_living_off_unit i).mp inside
  have a := actual_minimum_silent_nonunit_axis_tree_six F silent cn
  have card : T.card≤ 3 := Finset.card_image_le.trans few
  have dQ : Q.natDegree≤ 3 := (natDegree_nodalHull T).le.trans card
  have dP : P.natDegree≤ 4 := natDegree_mul_le_of_le (by simp : (X:K[X]).natDegree≤ 1) dQ
  have inj := (actual_minimum_delayed_visible_living_census strict ho f6 last D F).1
  have omitted : y i∉T := by
    intro hit
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hit
    obtain ⟨jS,earlier⟩ := Finset.mem_filter.mp hj
    have raw : nodes A j=nodes A i := by
      change (1:K)-nodes A j=1-nodes A i at eq
      calc
        nodes A j=1-(1-nodes A j) := (sub_sub_cancel _ _).symm
        _=1-(1-nodes A i) := by rw [eq]
        _=nodes A i := sub_sub_cancel _ _
    exact (ne_of_lt earlier) (inj jS inside raw).symm
  have isRoot (x : K) (inT : x∈T) : x=1∨originalLobattoClockD x=0 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp inT
    exact actual_minimum_three_unit_reflected_score strict ho f6 last D F three (Finset.mem_filter.mp hj).1
  have literal : mat A.transpose (weightedEval y b P) i=0 := by
    change (∑ j,A j i*weightedEval y b P j)=0
    apply Finset.sum_eq_zero
    intro j _
    by_cases before : j≤ i
    · rw [strict j i before,zero_mul]
    · rw [weightedEval_apply]
      by_cases raw : b j=0
      · rw [raw,mul_zero,mul_zero]
      · by_cases unit : nodes A j=1
        · have clocks : y j=0 := by change (1:K)-nodes A j=0; rw [unit,sub_self]
          simp [P,clocks]
        · have member : j∈minimumOffUnitLivingSuccessors A b i :=
            Finset.mem_filter.mpr ⟨(minimum_mem_living_off_unit j).mpr ⟨raw,unit⟩,lt_of_not_ge before⟩
          have root : Q.eval (y j)=0 :=
            nodalHull_eval_of_mem (Finset.mem_image.mpr ⟨j,member,rfl⟩ : y j∈T)
          simp [P,root]
  have r := reverse_primitive_next (A:=A) (b:=b) 3 P dP
  have paired := mem_annih.mp (primitiveBack_annih ho 6 4 (by decide) r) _ a
  change row (mat A.transpose (weightedEval y b P)-weightedEval y b (primitive P)) (coordinate i)=0 at paired
  rw [row_coordinate,Pi.sub_apply,literal,zero_sub,neg_eq_zero,weightedEval_apply] at paired
  exact law T (y i) card isRoot (actual_minimum_three_unit_reflected_score strict ho f6 last D F three inside)
    omitted ((mul_eq_zero.mp paired).resolve_right bi)

#print axioms actual_minimum_silent_nonunit_axis_tree_six
#print axioms actual_minimum_three_unit_last_four_offunit_active_of_law

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
