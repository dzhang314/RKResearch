module

public import ERK12WidthEighteenMinimumNoDeadSource
public import ERK12WidthEighteenPhysicalLastActive
public import ERK12WidthEighteenProtectedSuccessors
public import ERKLastUnitSeedAbsorption
public import ERKSwapParallelTerminalRows

@[expose] public section

/-! # Unconditional literal endpoint alternatives before the affine case -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse RKCert.Endpoint.WeightedClock FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

abbrev AlignedOrdinaryTwelveWidthEighteen (K : Type*) [Field K] : Prop :=
  ∃ (T : Matrix (Fin 18) (Fin 18) K) (w : Fin 18 → K),
    (∀ i j, i≤j → T i j=0) ∧ HasOrder 12 T w ∧ firstSeed T w=0

private theorem original_first_residual_at (i : Fin 18) :
    firstSeed A b i=(Aᵀ*ᵥb) i-b i*reflectedClock A i := by
  change reflectedStageRow A b 0 i=_
  have e : reflectedStageWeight A b 0=b := by
    funext k
    simp [reflectedStageWeight]
  simp only [reflectedStageRow,e,Nat.zero_add,Nat.cast_one,one_smul,Pi.sub_apply,
    reflectedStageWeight,pow_one]

private theorem exact_last_unit_alignment
    (T : Matrix (Fin 18) (Fin 18) K) (w : Fin 18 → K)
    (st : ∀ i j, i≤j → T i j=0) (ord : HasOrder 12 T w)
    (live : w (Fin.last 17)≠0) (unit : nodes T (Fin.last 17)=1) :
    AlignedOrdinaryTwelveWidthEighteen K := by
  obtain ⟨keep,_,_,o,f⟩ := strict_literal_last_seed_absorption
    (s:=17) st ord (by decide) live unit
  exact ⟨literalLastFirstSeedAbsorb T w,w,keep,o,f⟩

/-- A paid literal penultimate axis alone aligns an ordinary width-18
order-12 tableau. No minimal pure rank or invariant-row assumption is
needed: the axis makes the last tap zero and the penultimate a live unit. -/
theorem actual_width_eighteen_penultimate_axis_aligns
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (axis : coordinate (K:=K) penultimate18∈treeSpace A 9) :
    AlignedOrdinaryTwelveWidthEighteen K := by
  let t : Fin 18 := Fin.last 17
  let p : Fin 18 := penultimate18
  let r := firstSeed A b
  have bT : b t≠0 := actual_width_eighteen_last_physical_weight_ne_zero strict ho
  by_cases oneT : nodes A t=1
  · exact exact_last_unit_alignment A b strict ho bT oneT
  have yT : reflectedClock A t≠0 := by
    intro z
    exact oneT (eq_comm.mp (sub_eq_zero.mp z))
  have rt : r t≠0 := by
    change firstSeed A b t≠0
    rw [original_first_residual_at,show (Aᵀ*ᵥb) t=0 from mat_transpose_last strict _,
      zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero bT yT)
  have h10 : r∈annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have rp : r p=0 := (row_coordinate r p).symm.trans
    (mem_annih.mp h10 _ (treeSpace_mono A (by decide : 9≤10) axis))
  have mv : (mat A.transpose r) p=0 := by
    rw [←row_coordinate (mat A.transpose r) p,row_mat_transpose]
    exact mem_annih.mp h10 _ (mat_treeSpace A 9 axis)
  have noTap : A t p=0 := by
    rw [show (mat A.transpose r) p=A t p*r t from mat_transpose_penultimate strict _] at mv
    exact (mul_eq_zero.mp mv).resolve_right rt
  have column : mat A (coordinate (K:=K) p)=0 := by
    funext i
    rw [show mat A (coordinate p) i=row (A i) (coordinate p) from rfl,row_coordinate]
    by_cases e : i=t
    · simpa only [e,Pi.zero_apply] using noTap
    · have il : i≤p := by
        change i.val≤16
        have n : i.val≠17 := fun h=>e (Fin.ext h)
        have h := i.isLt
        omega
      exact strict i p il
  have bp : b p≠0 := fun z=>actual_width_eighteen_dead_raw_column_false strict ho p z column
  have oneP : nodes A p=1 := by
    change firstSeed A b p=0 at rp
    rw [original_first_residual_at,
      show (Aᵀ*ᵥb) p=A t p*b t from mat_transpose_penultimate strict _,
      noTap,zero_mul,zero_sub,neg_eq_zero] at rp
    exact eq_comm.mp (sub_eq_zero.mp ((mul_eq_zero.mp rp).resolve_left bp))
  let e : Equiv.Perm (Fin 18) := Equiv.swap p t
  have st : ∀ i j, i≤j → (A.submatrix e e) i j=0 := strict_swap_last_two strict noTap
  have ord : HasOrder 12 (A.submatrix e e) (b ∘ e) := by
    intro u h
    change (u.factorial : K)*row (b ∘ e) (Φ u (A.submatrix e e))=1
    rw [erk_permute_phi,erk_permute_row]
    exact ho u h
  have turn : e t=p := Equiv.swap_apply_right p t
  have live : (b ∘ e) t≠0 := by change b (e t)≠0; rwa [turn]
  have unit : nodes (A.submatrix e e) t=1 := by
    have h := erk_permute_phi A e (.leaf ◂ .leaf)
    have c : nodes (A.submatrix e e)=nodes A ∘ e := by
      simpa only [Φ,one_mul] using h
    rw [c]
    change nodes A (e t)=1
    rwa [turn]
  exact exact_last_unit_alignment (A.submatrix e e) (b ∘ e) st ord live unit

/-- Unless a same-width aligned tableau already exists, the original
last clock is off-unit, the original last first residual is live, and
the genuine grade-nine dual sees the penultimate physical position. -/
theorem actual_width_eighteen_nonalignable_terminal_contacts
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (no : ¬AlignedOrdinaryTwelveWidthEighteen K) :
    reflectedClock A (Fin.last 17)≠0 ∧ firstSeed A b (Fin.last 17)≠0 ∧
      ∃ r∈annih (treeSpace A 9), r penultimate18≠0 := by
  have live := actual_width_eighteen_last_physical_weight_ne_zero strict ho
  have y : reflectedClock A (Fin.last 17)≠0 := by
    intro z
    have one : nodes A (Fin.last 17)=1 := eq_comm.mp (sub_eq_zero.mp z)
    exact no (exact_last_unit_alignment A b strict ho live one)
  refine ⟨y,?_ ,?_⟩
  · rw [original_first_residual_at,show (Aᵀ*ᵥb) (Fin.last 17)=0 from mat_transpose_last strict _,
      zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero live y)
  · by_contra h
    have axis := coordinate_mem_of_annih_zero (treeSpace A 9) penultimate18
      (fun r hr=>by by_contra nz; exact h ⟨r,hr,nz⟩)
    exact no (actual_width_eighteen_penultimate_axis_aligns strict ho axis)

#print axioms actual_width_eighteen_penultimate_axis_aligns
#print axioms actual_width_eighteen_nonalignable_terminal_contacts

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
