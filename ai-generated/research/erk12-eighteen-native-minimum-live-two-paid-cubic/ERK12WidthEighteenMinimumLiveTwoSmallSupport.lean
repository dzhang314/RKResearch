module
public import ERK12WidthEighteenMinimumLiveTwoEarlyPrimitive
public import ERK12WidthEighteenMinimumLiveTwoFourMarks
public import ERKNativePositiveDoubleShadow

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

def minimumLiveOffNonoriginActive (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→ K) :
    Finset (Fin 18) := by
  classical
  exact ((minimumLivingOffUnit A b).erase 0).filter (fun i=>quadraticSeed A b i≠0)

theorem mem_minimumLiveOffNonoriginActive (i : Fin 18) :
    i∈minimumLiveOffNonoriginActive A b ↔
      i≠0 ∧ i∈minimumLivingOffUnit A b ∧ quadraticSeed A b i≠0 := by
  simp [minimumLiveOffNonoriginActive,and_assoc]

/-- If the nonorigin active bank has size at most three, there
is a literal earliest silent score outside the physical origin.
The required paid polygon shadow is at this exact row. -/
theorem actual_minimum_live_two_choose_early_silent_nonorigin
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0) (two : (minimumLivingUnit A b).card=2)
    (few : (minimumLiveOffNonoriginActive A b).card≤ 3) :
    let S := minimumLivingOffUnit A b
    ∃ x∈S,x≠0 ∧ nodes A x≠0 ∧ quadraticSeed A b x=0 ∧
      (∀ i∈S,i< x → i≠0 → quadraticSeed A b i≠0) := by
  dsimp only
  let S := minimumLivingOffUnit A b
  let H := minimumLiveOffNonoriginActive A b
  let Z := (S.erase 0).filter (fun i=>quadraticSeed A b i=0)
  obtain ⟨seven,zero,inClock,_⟩ := actual_minimum_live_origin_has_seven_scores strict ho f6 last D F origin two
  have n : (S.erase 0).card=6 := by
    rw [Finset.card_erase_of_mem (show (0:Fin 18)∈S from zero),show S.card=7 from seven]
  have sum : H.card+Z.card=(S.erase 0).card := by
    simpa only [H,Z,S,minimumLiveOffNonoriginActive,not_not] using
      (Finset.card_filter_add_card_filter_not (s:=S.erase 0) (fun i=>quadraticSeed A b i≠0))
  change H.card≤ 3 at few
  have zLive : Z.Nonempty := Finset.card_pos.mp (by omega)
  let x := Z.min' zLive
  have atX : x∈Z := Finset.min'_mem _ _
  obtain ⟨before,hz⟩ := Finset.mem_filter.mp atX
  obtain ⟨nx,inS⟩ := Finset.mem_erase.mp before
  have xClock : nodes A x≠0 := fun e=>nx (inClock inS zero (e.trans (minimum_strict_origin_clock_zero strict).symm))
  refine ⟨x,inS,nx,xClock,hz,?_⟩
  intro i iS prior ni
  intro ih
  have iZ : i∈Z := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ni,iS⟩,ih⟩
  exact (not_lt_of_ge (Finset.min'_le Z i iZ)) prior

private theorem minimum_cover_two_clocks (T : Finset K) (few : T.card≤ 2) :
    ∃ a d : K,∀ x∈T,x=a∨x=d := by
  by_cases same : T.card=2
  · obtain ⟨a,d,_,rfl⟩ := Finset.card_eq_two.mp same
    exact ⟨a,d,by simp⟩
  · obtain ⟨a,inc⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : T.card≤ 1)
    exact ⟨a,a,fun x hx=>Or.inl (Finset.mem_singleton.mp (inc hx))⟩

/-- The two-square probe forbids fewer than three actual nonorigin
active off-unit marks in the genuine two-unit live-origin case. -/
theorem actual_minimum_live_two_three_nonorigin_marks
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0) (two : (minimumLivingUnit A b).card=2) :
    3≤ (minimumLiveOffNonoriginActive A b).card := by
  by_contra! few
  let S := minimumLivingOffUnit A b
  let H := minimumLiveOffNonoriginActive A b
  let T := H.image (nodes A)
  obtain ⟨seven,_,inj,_⟩ := actual_minimum_live_origin_has_seven_scores strict ho f6 last D F origin two
  obtain ⟨x,xS,_,xNz,_,previous⟩ :=
    actual_minimum_live_two_choose_early_silent_nonorigin strict ho f6 last D F origin two (by omega)
  change H.card< 3 at few
  have atMost : T.card≤ 2 := Finset.card_image_le.trans (by omega)
  obtain ⟨a,d,cover⟩ := minimum_cover_two_clocks T atMost
  let Q : K[X] := X*(X-C a)^2*(X-C d)^2
  have degree : Q.natDegree≤ 5 := by
    have square (v : K) : ((X-C v)^2 : K[X]).natDegree≤ 2 := by
      rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    exact natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (by simp : (X:K[X]).natDegree≤ 1) (square a)) (square d)
  have q0 : Q.eval 0=0 := by simp [Q]
  have qWhere (i : Fin 18) (iS : i∈S) (i0 : i≠0) (iH : quadraticSeed A b i≠0) :
      Q.eval (nodes A i)=0 := by
    have here : nodes A i∈T := Finset.mem_image.mpr ⟨i,(mem_minimumLiveOffNonoriginActive i).mpr ⟨i0,iS,iH⟩,rfl⟩
    rcases cover _ here with ia|id'
    · simp [Q,ia]
    · simp [Q,id']
  have due := actual_minimum_seven_score_early_primitive_zero strict ho f6 D F S seven inj
    (fun i iS => ((minimum_mem_living_off_unit i).mp iS).1)
    (fun i iS => ((minimum_mem_living_off_unit i).mp iS).2)
    xS previous Q degree q0 qWhere
  exact (ne_of_gt (primitive_X_two_squared_factors_positive a d xNz)) due

/-- The verified four-mark exit and the two-square paid test leave
exactly three nonorigin active marks and an h-silent physical origin.
The real Jacobi cubic primitive test is the only new scalar task
for this actual live-two case. -/
theorem actual_minimum_live_two_remaining_active_support
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0) (two : (minimumLivingUnit A b).card=2) :
    (minimumLiveOffNonoriginActive A b).card=3 ∧ quadraticSeed A b 0=0 := by
  let S := minimumLivingOffUnit A b
  let H := minimumLiveOffNonoriginActive A b
  let L := S.filter (fun i=>quadraticSeed A b i≠0)
  let T := L.image (reflectedClock A)
  obtain ⟨_,originMem,_,inj⟩ := actual_minimum_live_origin_has_seven_scores strict ho f6 last D F origin two
  have Tcard : T.card=L.card :=
    Finset.card_image_of_injOn (fun _ iL _ jL eq=>inj (Finset.mem_filter.mp iL).1 (Finset.mem_filter.mp jL).1 eq)
  have low : L.card≤ 3 := by
    by_contra! large
    apply actual_minimum_live_origin_two_unit_four_marks_false strict ho f6 last D F origin two T (by omega)
    intro a aT
    obtain ⟨i,iL,value⟩ := Finset.mem_image.mp aT
    obtain ⟨iS,iH⟩ := Finset.mem_filter.mp iL
    obtain ⟨live,unit⟩ := (minimum_mem_living_off_unit i).mp iS
    exact ⟨i,live,unit,iH,value⟩
  have floor : 3≤ H.card := actual_minimum_live_two_three_nonorigin_marks strict ho f6 last D F origin two
  have heq : H=L.erase 0 := by
    ext i
    change i∈minimumLiveOffNonoriginActive A b ↔ i∈L.erase 0
    simp [L,S,mem_minimumLiveOffNonoriginActive,and_assoc]
  change H.card=3 ∧ _
  rw [heq] at floor ⊢
  refine ⟨le_antisymm ((Finset.card_le_card (Finset.erase_subset _ _)).trans low) floor,?_⟩
  by_contra no
  have present : (0:Fin 18)∈L := Finset.mem_filter.mpr ⟨originMem,no⟩
  rw [Finset.card_erase_of_mem present] at floor
  omega

#print axioms actual_minimum_live_two_choose_early_silent_nonorigin
#print axioms actual_minimum_live_two_three_nonorigin_marks
#print axioms actual_minimum_live_two_remaining_active_support

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
