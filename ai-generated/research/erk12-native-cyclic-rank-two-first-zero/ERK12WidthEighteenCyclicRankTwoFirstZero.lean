module

public import ERK12WidthEighteenCyclicRankTwoCensus
public import RKPaidPhysicalPrimitiveSite

@[expose] public section

/-! # Actual forward primitives at the first original off-core head zero -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem CyclicActualHeadFrame.rank_two_off_core_head_zero_sixth
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) {i : Fin 18}
    (off : cyclicInternalNullWeights A b i≠0) (wi : w i=0)
    {v : Fin 18→K} (v6 : v∈zeroSpace A 6) : v i=0 := by
  rw [M.head.six] at v6
  obtain ⟨u,hu,P,_,eq⟩ := HeadFiber.exists_poly v6
  rw [eq,Pi.add_apply,M.core_read_zero off hu,weightedEval_apply,wi,mul_zero,zero_add]

/-- The first nonorigin off-core head zero and the original
forward primitives it forces. The unshifted primitive requires
the extra actual condition that the scalar trace vanish at zero. -/
structure CyclicRankTwoFirstHeadZero (A : Matrix (Fin 18) (Fin 18) K)
    (b w : Fin 18→K) (R : K[X]) (j : Fin 18) : Prop where
  nonorigin : j≠0
  offCore : cyclicInternalNullWeights A b j≠0
  zeroHead : w j=0
  nonzeroClock : nodes A j≠0
  earlierActive : ∀ i : Fin 18,i<j → i≠0 → cyclicInternalNullWeights A b i≠0 →
    firstSeed A b i≠0
  forward : (primitive (X*R)).eval (nodes A j)=0
  unshifted : R.eval 0=0 → (primitive R).eval (nodes A j)=0

theorem CyclicActualHeadFrame.rank_two_first_head_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) {R H : K[X]}
    (T : CyclicPaidQuarticHead A b w R H) :
    ∃ j,CyclicRankTwoFirstHeadZero A b w R j := by
  classical
  let a := cyclicInternalNullWeights A b
  let g := firstSeed A b
  let Q := originalCyclicQuietOffCoreSites A b
  let B : Finset (Fin 18) := Finset.univ.filter (fun i=>i≠0 ∧ a i≠0 ∧ w i=0)
  have q3 := (M.rank_two_exact_physical_census strict ho f6 nonaligned noEigen escape).2.2
  have offZero (i : Fin 18) (i0 : i≠0) (off : a i≠0) (silent : g i=0) : w i=0 := by
    have live : b i≠0 := fun e=>off ((cyclic_internal_null_weights_zero i).mpr ⟨i0,e,silent⟩)
    exact M.dormant_head_zero live silent
  have bIn (i : Fin 18) (i0 : i≠0) (off : a i≠0) (wi : w i=0) : i∈B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,i0,off,wi⟩
  have found : B.Nonempty := by
    by_contra absent
    have sub : Q⊆({0}:Finset (Fin 18)) := by
      intro i hi
      apply Finset.mem_singleton.mpr
      by_contra i0
      obtain ⟨gi,ai⟩ := (mem_originalCyclicQuietOffCoreSites i).mp hi
      exact absent ⟨i,bIn i i0 ai (offZero i i0 ai gi)⟩
    have n := Finset.card_le_card sub
    change Q.card=3 at q3
    rw [Finset.card_singleton] at n
    omega
  let j := B.min' found
  obtain ⟨j0,jo,jw⟩ := (Finset.mem_filter.mp (Finset.min'_mem B found)).2
  have earlier (i : Fin 18) (ij : i<j) (i0 : i≠0) (io : a i≠0) : g i≠0 := by
    intro gi
    exact (not_le_of_gt ij) (Finset.min'_le B i (bIn i i0 io (offZero i i0 io gi)))
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ i : Fin 18,A 0 i*1)=0
    exact Finset.sum_eq_zero (fun i _=>by rw [strict _ _ (Fin.zero_le i),zero_mul])
  have ao : a (0:Fin 18)≠0 :=
    fun e=>((cyclic_internal_null_weights_zero 0).mp e).1 rfl
  have w0 : w 0=0 := origin_zeroSpace strict 4 T.quartic
  have cj : nodes A j≠0 := fun e=>j0 (M.off_core_head_zero_clock_injective
    strict ho f6 nonaligned noEigen escape jo ao jw w0 (e.trans c0.symm))
  let u : Fin 18→K := fun i=>if a i=0 then evalNodes A R i-w i else 0
  let s := evalNodes A R-w-u
  have uU : u∈U := by
    rw [M.physicalCore]
    apply mem_ghostSpace.mpr
    intro i
    change a i*u i=0
    by_cases zi : a i=0 <;> simp [u,zi]
  obtain ⟨_,_,_,eq4⟩ := actual_minimum_cyclic_rank_two_quartic_four strict ho f6
    nonaligned noEigen escape M.head
  have u4 : u∈zeroSpace A 4 := by rw [eq4]; exact (show U≤U⊔K∙w from le_sup_left) uU
  have se : s-evalNodes A R=-w-u := by dsimp only [s]; abel
  have s4 : s-evalNodes A R∈zeroSpace A 4 := by
    rw [se]
    exact (zeroSpace A 4).sub_mem ((zeroSpace A 4).neg_mem T.quartic) u4
  have prior (i : Fin 18) (ij : i<j) (i0 : i≠0) : s i=0 := by
    by_cases ai : a i=0
    · simp [s,u,ai]
    · simp [s,u,ai,T.trace i (earlier i ij i0 ai)]
  let C := diag (nodes A)
  have cp : evalNodes A (X*R)=C (evalNodes A R) := by
    funext i
    simp only [evalNodes_apply,eval_mul,eval_X,C,diag_apply]
  have s5 : C s-evalNodes A (X*R)∈zeroSpace A 5 := by
    rw [cp,←map_sub]
    exact diag_zeroSpace A 4 s4
  have csBefore (i : Fin 18) (ij : i<j) : C s i=0 := by
    rw [show C s i=nodes A i*s i from rfl]
    by_cases i0 : i=0
    · rw [i0,c0,zero_mul]
    · rw [prior i ij i0,mul_zero]
  have sBefore (r0 : R.eval 0=0) (i : Fin 18) (ij : i<j) : s i=0 := by
    by_cases i0 : i=0
    · rw [i0]
      simp [s,u,ao,c0,w0,r0]
    · exact prior i ij i0
  have pure {v : Fin 18→K} (v6 : v∈zeroSpace A 6) : v j=0 :=
    M.rank_two_off_core_head_zero_sixth jo jw v6
  have degree : (X*R).natDegree≤5 := natDegree_mul_le_of_le (by simp) T.degree
  refine ⟨j,j0,jo,jw,cj,earlier,?_,?_⟩
  · exact paid_causal_primitive_zero strict degree s5 csBefore (fun _ h=>pure h)
  · intro r0
    exact paid_causal_primitive_zero strict T.degree s4 (sBefore r0)
      (fun _ h=>pure (zeroSpace_mono A (by decide : 5≤6) h))

#print axioms CyclicActualHeadFrame.rank_two_off_core_head_zero_sixth
#print axioms CyclicActualHeadFrame.rank_two_first_head_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
