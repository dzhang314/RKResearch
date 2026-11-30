module
public import ERK12WidthEighteenSaturatedSpillPrimitives
public import ERK12WidthEighteenSharpInvariantCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Complete any origin-anchored raw one-clock column into the
explicit invariant kernel by using a true later raw h-active row.
Its prefix reads are unchanged, even if its original h mass is zero. -/
theorem sharp_raw_fibre_fill_with_later_active
    {cut i : Fin 18} (later : cut ≤ i) (nonOrigin : i≠0)
    (rawI : b i=0) (active : quadraticSeed A b i≠0)
    {a : K} (atI : reflectedClock A i=a)
    {v : Fin 18 → K} (rawV : v∈ghostSpace b) (anchor : v 0=0)
    (only : ∀ j,v j≠0 → reflectedClock A j=a) :
    ∃ u∈sharpRawAnchoredBalanced A b,∀ j : Fin 18,j < cut → u j=v j := by
  let h := quadraticSeed A b
  let p := row h v/h i
  let u := v-p • coordinate (K:=K) i
  have rawU : u∈ghostSpace b :=
    (ghostSpace b).sub_mem rawV ((ghostSpace b).smul_mem _ (axis_in_ghostSpace rawI))
  have aU : u 0=0 := by simp [u,coordinate,Ne.symm nonOrigin,anchor]
  have one (j : Fin 18) (jv : u j≠0) : reflectedClock A j=a := by
    by_cases ji : j=i
    · rwa [ji]
    · by_cases vj : v j=0
      · exact (jv (by simp [u,coordinate,ji,vj])).elim
      · exact only j vj
  have mass : row h u=0 := by
    change row h (v-(row h v/h i) • coordinate (K:=K) i)=0
    rw [map_sub,map_smul,row_coordinate,smul_eq_mul,div_mul_cancel₀ _ active,sub_self]
  refine ⟨u,mem_sharpRawAnchoredBalanced.mpr ⟨⟨rawU,aU⟩,fun z=>?_⟩,?_⟩
  · change clockCharge h (reflectedClock A) u z=0
    rw [clockCharge_single_clock one,mass,ite_self]
  · intro j earlier
    have off : j≠i := fun eq=>not_lt_of_ge later (eq ▸ earlier)
    simp [u,coordinate,off]

/-- If every active raw peer at a clock is already measured, a
nonzero constant read cleared by the true invariant core forces
such active raw peers to appear in at least a pair. -/
theorem sharp_raw_constant_pool_needs_second_peer
    {cut : Fin 18} {a κ : K} (nz : κ≠0)
    {g : Fin 18 → K} (core : g∈sharpRawAnchoredBalanced A b)
    (full : ∀ i,b i=0 → quadraticSeed A b i≠0 → reflectedClock A i=a → i < cut)
    (constant : ∀ i,i < cut → b i=0 → reflectedClock A i=a → g i=κ)
    {i : Fin 18} (raw : b i=0) (hn : quadraticSeed A b i≠0)
    (atI : reflectedClock A i=a) :
    ∃ j : Fin 18,j≠i ∧ j < cut ∧ b j=0 ∧ quadraticSeed A b j≠0 ∧ reflectedClock A j=a := by
  obtain ⟨⟨gRaw,_⟩,zero⟩ := mem_sharpRawAnchoredBalanced.mp core
  have gi : g i≠0 := by rw [constant i (full i raw hn atI) raw atI]; exact nz
  have active : quadraticSeed A b i*g i≠0 := mul_ne_zero hn gi
  obtain ⟨j,ne,clock,act⟩ := zero_clock_pool_has_other (zero a) atI active
  obtain ⟨jh,live⟩ := mul_ne_zero_iff.mp act
  have jr : b j=0 := (mul_eq_zero.mp (mem_ghostSpace.mp gRaw j)).resolve_right live
  exact ⟨j,ne,full j jr jh clock,jr,jh,clock⟩


/-- Exact structural criterion for a raw clock-head read visible
beyond the core on the measured original prefix. Such a read needs
at least one active raw h-site at this clock, and all of them must
already be early. This does not presume any head polynomial. -/
theorem sharp_raw_nonclearable_prefix_requires_all_active
    {cut : Fin 18} (cut0 : cut≠0) (a : K)
    {w : Fin 18 → K} (raw : w∈ghostSpace b) (origin : w 0=0)
    (witness : ¬ ∃ u∈sharpRawAnchoredBalanced A b,
      ∀ i : Fin 18,i < cut → reflectedClock A i=a → u i=w i) :
    (∃ i : Fin 18,b i=0 ∧ quadraticSeed A b i≠0 ∧ reflectedClock A i=a) ∧
      ∀ i : Fin 18,b i=0 → quadraticSeed A b i≠0 → reflectedClock A i=a → i < cut := by
  classical
  let y := reflectedClock A
  let h := quadraticSeed A b
  let v := clockPart y a w
  have vRaw : v∈ghostSpace b := mem_ghostSpace.mpr (fun i=>by
    by_cases atA : y i=a
    · simpa [v,clockPart,atA] using mem_ghostSpace.mp raw i
    · simp [v,clockPart,atA])
  have vOrigin : v 0=0 := by simp [v,clockPart,origin]
  have vOnly (i : Fin 18) (nz : v i≠0) : y i=a := by
    by_contra away
    exact nz (by simp [v,clockPart,away])
  constructor
  · by_contra missed
    have mass : row h v=0 := by
      simp only [row_apply,dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      by_contra active
      obtain ⟨hI,vI⟩:=mul_ne_zero_iff.mp active
      exact missed ⟨i,(mul_eq_zero.mp (mem_ghostSpace.mp vRaw i)).resolve_right vI,hI,vOnly i vI⟩
    have core : v∈sharpRawAnchoredBalanced A b := by
      apply mem_sharpRawAnchoredBalanced.mpr
      refine ⟨⟨vRaw,vOrigin⟩,fun z=>?_⟩
      change clockCharge h y v z=0
      rw [clockCharge_single_clock vOnly,mass,ite_self]
    exact witness ⟨v,core,fun i _ atA=>by simp [v,clockPart,y,atA]⟩
  · intro i iRaw iH atI
    by_contra notEarly
    have later : cut ≤ i := le_of_not_gt notEarly
    have nonOrigin : i≠0 := fun e=>cut0 (le_antisymm (e ▸ later) (Fin.zero_le _))
    obtain ⟨u,core,agrees⟩ :=
      sharp_raw_fibre_fill_with_later_active later nonOrigin iRaw iH atI vRaw vOrigin vOnly
    apply witness
    refine ⟨u,core,fun j early atJ=>?_⟩
    rw [agrees j early]
    simp [v,clockPart,y,atJ]

/-- A nonclearable raw head at a clock whose nonzero constant
has been cleared by the actual core costs two measured physical
raw rows. The delayed Q=0 physical relation supplies the constant
premise at every observed nonmodel nonzero clock. -/
theorem sharp_raw_nonclearable_constant_cost_two
    {cut : Fin 18} (cut0 : cut≠0) (a : K) {κ : K} (nz : κ≠0)
    {w g : Fin 18 → K} (raw : w∈ghostSpace b) (origin : w 0=0)
    (core : g∈sharpRawAnchoredBalanced A b)
    (constant : ∀ i,i < cut → b i=0 → reflectedClock A i=a → g i=κ)
    (detected : ¬ ∃ u∈sharpRawAnchoredBalanced A b,
      ∀ i : Fin 18,i < cut → reflectedClock A i=a → u i=w i) :
    ∃ i j : Fin 18,i≠j ∧ i < cut ∧ j < cut ∧ b i=0 ∧ b j=0 ∧
      quadraticSeed A b i≠0 ∧ quadraticSeed A b j≠0 ∧
      reflectedClock A i=a ∧ reflectedClock A j=a := by
  obtain ⟨⟨i,rawI,hI,atI⟩,full⟩ :=
    sharp_raw_nonclearable_prefix_requires_all_active cut0 a raw origin detected
  obtain ⟨j,ne,early,rawJ,hJ,atJ⟩ :=
    sharp_raw_constant_pool_needs_second_peer nz core full constant rawI hI atI
  exact ⟨i,j,ne.symm,full i rawI hI atI,early,rawI,rawJ,hI,hJ,atI,atJ⟩

#print axioms sharp_raw_fibre_fill_with_later_active
#print axioms sharp_raw_constant_pool_needs_second_peer
#print axioms sharp_raw_nonclearable_prefix_requires_all_active
#print axioms sharp_raw_nonclearable_constant_cost_two

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
