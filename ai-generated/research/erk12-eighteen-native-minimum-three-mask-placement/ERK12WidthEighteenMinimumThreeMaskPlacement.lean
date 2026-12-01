module
public import ERK12WidthEighteenMinimumDormantOneClock
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial Module LiveCore RKCert.Endpoint
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix (Fin 18) (Fin 18) K}

/-- Original-coordinate readout of the three uniform mask sources.
Only the terminal may be a core-supported stage that is not itself
a mask source. The bank is tied to its actual paid invariant U. -/
structure MinimumThreeMaskBank (A : Matrix (Fin 18) (Fin 18) K)
    (U : Submodule K (Fin 18→ K)) where
  sources : Finset (Fin 18)
  card : sources.card=3
  beforeTerminal : ∀ i∈sources,i< Fin.last 17
  originNot : (0:Fin 18)∉sources
  mask : Fin 18→ Fin 18→ K
  maskMem : ∀ i∈sources,mask i∈U
  maskBefore : ∀ i∈sources,∀ j< i,mask i j=0
  maskUsed : ∀ i∈sources,mat A (mask i)≠0
  measure : ∀ u∈U,(∀ i∈sources,u i=0)→ u=0
  coveredBeforeTerminal : ∀ i< Fin.last 17,live U i→ i∈sources
  indicator : Fin 18→ K
  indicatorMem : indicator∈U
  indicatorExact : ∀ i,indicator i=if live U i then 1 else 0

private theorem two_affine_roots_same {Q : K[X]} (deg : Q.degree< (2:WithBot ℕ)) (nz : Q≠0)
    {x y : K} (hx : Q.eval x=0) (hy : Q.eval y=0) : x=y := by
  by_contra no
  apply nz
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ({x,y}:Finset K)
  · rwa [Finset.card_pair no]
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption

/-- If original off-core live head clocks are unrepeated before
terminal and any zero-clock off-core dormant is the physical
origin, every literal mask source lies at indices 1 through 4
(zero based). The input is never a normalized clock quotient. -/
theorem actual_minimum_three_mask_sources_early
    (strict : ∀ i k,i≤ k→ A i k=0)
    {U : Submodule K (Fin 18→ K)} {w : Fin 18→ K} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤ zeroSpace A 4) (bank : MinimumThreeMaskBank A U)
    (headInj : Set.InjOn (nodes A)
      {i | i< Fin.last 17 ∧ ¬live U i ∧ w i≠0})
    (quietOrigin : ∀ i,¬live U i→ w i=0→ nodes A i=0→ i=0) :
    ∀ i∈bank.sources,1≤ i.val ∧ i.val≤ 4 := by
  classical
  let S := bank.sources
  have unused0 : (0:Fin 18)∉S := bank.originNot
  have some : S.Nonempty := Finset.card_pos.mp (by change 0< bank.sources.card; rw [bank.card]; decide)
  let m := S.max' some
  have mS : m∈S := Finset.max'_mem _ _
  have mLast : m< Fin.last 17 := bank.beforeTerminal m mS
  have high (i : Fin 18) (is : i∈S) : i≤ m := Finset.le_max' _ _ is
  have u5 : mat A (bank.mask m)∈zeroSpace A 5 :=
    mat_zeroSpace_charZero A 4 (inside (bank.maskMem m mS))
  rw [Head.five] at u5
  obtain ⟨f,fu,Q,degree,expr⟩ := HeadFiber.exists_poly u5
  have qNz : Q≠0 := by
    intro zero
    rw [zero,map_zero,add_zero] at expr
    have inc : mat A (bank.mask m)∈U := expr.symm ▸ fu
    apply bank.maskUsed m mS
    apply bank.measure _ inc
    intro j js
    exact causal_mat strict j _ (fun i ht=>
      bank.maskBefore m mS i (lt_of_lt_of_le ht (high j js)))
  let H := (Finset.Iio m).filter (fun i=>¬live U i ∧ w i≠0)
  have headRoot (i : Fin 18) (hi : i∈H) : Q.eval (nodes A i)=0 := by
    obtain ⟨earlier,outside,seen⟩ := Finset.mem_filter.mp hi
    have e := congrFun expr i
    change mat A (bank.mask m) i = f i+weightedEval (nodes A) w Q i at e
    have az : mat A (bank.mask m) i=0 := causal_mat strict i _
      (fun j ji=>bank.maskBefore m mS j (lt_trans ji (Finset.mem_Iio.mp earlier)))
    rw [az,val_eq_zero_of_not_live outside fu,zero_add,weightedEval_apply] at e
    exact (mul_eq_zero.mp e.symm).resolve_right seen
  have hc (i : Fin 18) (hi : i∈H) :
      i< Fin.last 17 ∧ ¬live U i ∧ w i≠0 := by
    obtain ⟨early,out,seen⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_Iio.mp early).trans mLast,out,seen⟩
  have headOne : H.card≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact headInj (hc i hi) (hc j hj)
      (two_affine_roots_same degree qNz (headRoot i hi) (headRoot j hj))
  obtain ⟨a,common⟩ : ∃ a : K,∀ i∈H,nodes A i=a := by
    by_cases yes : H.Nonempty
    · obtain ⟨j,hj⟩ := yes
      exact ⟨nodes A j,fun i hi=>two_affine_roots_same degree qNz (headRoot i hi) (headRoot j hj)⟩
    · exact ⟨0,fun i hi=>(yes ⟨i,hi⟩).elim⟩
  have dormant (i : Fin 18) (early : i< m) (out : ¬live U i) (w0 : w i=0) : nodes A i=0 := by
    by_contra nz
    let T := (Finset.Iio m).filter (fun j=>¬live U j ∧ w j=0 ∧ nodes A j≠0)
    have nonempty : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr early,out,w0,nz⟩⟩
    let j := T.min' nonempty
    have atJ : j∈T := Finset.min'_mem _ _
    obtain ⟨jm,ju,jw,jclock⟩ := Finset.mem_filter.mp atJ
    apply actual_minimum_dormant_with_one_predecessor_clock_false strict Head inside
      bank.indicatorMem bank.indicatorExact ju jw jclock a
    intro k kj ku
    have km : k< m := kj.trans (Finset.mem_Iio.mp jm)
    by_cases kw : w k=0
    · left
      by_contra kc
      have kt : k∈T := Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr km,ku,kw,kc⟩
      exact (not_lt_of_ge (Finset.min'_le T k kt)) kj
    · exact Or.inr (common k (Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr km,ku,kw⟩))
  have inc : Finset.Iio m⊆(S.erase m∪{0})∪H := by
    intro i hi
    have lt := Finset.mem_Iio.mp hi
    by_cases supported : live U i
    · have is : i∈S := bank.coveredBeforeTerminal _ (lt.trans mLast) supported
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_erase.mpr ⟨ne_of_lt lt,is⟩))))
    · by_cases wz : w i=0
      · have iz := quietOrigin i supported wz (dormant i lt supported wz)
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (by simpa using iz))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,supported,wz⟩))
  have count := Finset.card_le_card inc
  have b₁ := Finset.card_union_le (S.erase m) ({0}:Finset (Fin 18))
  have b₂ := Finset.card_union_le (S.erase m∪({0}:Finset (Fin 18))) H
  have lb : (S.erase m).card=2 := by
    rw [Finset.card_erase_of_mem mS,show S.card=3 from bank.card]
  rw [Fin.card_Iio] at count
  rw [lb,Finset.card_singleton] at b₁
  have m4 : m.val≤ 4 := by omega
  intro i hi
  have before : i.val≤ m.val := high i hi
  have pn : i.val≠0 := fun z=>unused0 ((Fin.ext z : i=(0:Fin 18)) ▸ hi)
  omega

#print axioms actual_minimum_three_mask_sources_early

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
