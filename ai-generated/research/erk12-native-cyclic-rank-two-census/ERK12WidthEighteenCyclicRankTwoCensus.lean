module

public import ERK12WidthEighteenCyclicRankTwoHeadFit

@[expose] public section

/-! # Exact original physical census for the length-two cyclic head -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Every vector supported on original residual-null coordinates
belongs to the genuine sixth numerical space. This is a statement
about all physical coefficients, not a quotient by equal clocks. -/
theorem actual_minimum_cyclic_residual_null_space
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1) :
    ghostSpace (firstSeed A b)≤treeSpace A 6 := by
  let g := firstSeed A b
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have band := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).1
  intro v hv
  rw [←annih_annih (treeSpace A 6)]
  apply mem_annih.mpr
  intro z hz
  rw [←T.measured.backFull,band 4 (by decide)] at hz
  obtain ⟨P,_,rfl⟩ := mem_weightedBand.mp hz
  rw [row_apply,dotProduct_comm,←row_apply]
  simp only [row_apply,dotProduct,weightedEval_apply]
  exact Finset.sum_eq_zero (fun i _=>by rw [mul_assoc,mem_ghostSpace.mp hv i,mul_zero])

/-- After multiplying on original coordinates by the first
residual, the sixth numerical space is exactly the weighted
degree-six scalar band at the ordinary original abscissae. -/
theorem CyclicActualHeadFrame.rank_two_sixth_weighted_band
    (ho : HasOrder 12 A b) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) {R H : K[X]}
    (T : CyclicPaidQuarticHead A b w R H) :
    (treeSpace A 6).map (diag (firstSeed A b))=
      weightedBand (nodes A) (firstSeed A b) 7 := by
  let g := firstSeed A b
  apply le_antisymm
  · rintro _ ⟨v,v6,rfl⟩
    obtain ⟨P,Q,u,pd,qd,uU,eq⟩ := M.rank_two_sixth_model ho v6
    have q2 : Q.natDegree≤2 := by
      by_cases q0 : Q=0
      · simp [q0]
      · have d : Q.natDegree<3 := (natDegree_lt_iff_degree_lt q0).mpr qd
        exact Nat.le_of_lt_succ d
    have d : (P+R*Q).natDegree≤6 :=
      natDegree_add_le_of_le pd (natDegree_mul_le_of_le T.degree q2)
    apply mem_weightedBand.mpr
    have d' : (((P+R*Q).natDegree:ℕ):WithBot ℕ)<((7:ℕ):WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le d)
    refine ⟨P+R*Q,degree_le_natDegree.trans_lt d',?_⟩
    funext i
    by_cases gi : g i=0
    · simp only [weightedEval_apply,diag_apply,show firstSeed A b i=0 from gi,mul_zero,zero_mul]
    · have ui := M.core_read_zero
        (fun e=>gi ((cyclic_internal_null_weights_zero i).mp e).2.2) uU
      simp only [eq,weightedEval_apply,diag_apply,evalNodes_apply,Pi.add_apply,ui,zero_add,
        eval_add,eval_mul,T.trace i gi]
      ring
  · intro v hv
    obtain ⟨P,pd,fit⟩ := mem_weightedBand.mp hv
    have h6 : P.natDegree≤6 := by
      by_cases p0 : P=0
      · simp [p0]
      · have d := (natDegree_lt_iff_degree_lt p0).mpr pd
        omega
    refine ⟨evalNodes A P,evalNodes_mem_treeSpace A P h6,?_⟩
    funext i
    simpa only [diag_apply,evalNodes_apply,weightedEval_apply,mul_comm] using congrFun fit i

/-- The original residual-null coordinates outside the three
literal core sites. The origin is included exactly when quiet. -/
def originalCyclicQuietOffCoreSites (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    Finset (Fin 18) :=
  (physicalZeroSites (firstSeed A b)).filter (fun i=>cyclicInternalNullWeights A b i≠0)

@[simp] theorem mem_originalCyclicQuietOffCoreSites (i : Fin 18) :
    i∈originalCyclicQuietOffCoreSites A b ↔
      firstSeed A b i=0 ∧ cyclicInternalNullWeights A b i≠0 := by
  simp [originalCyclicQuietOffCoreSites]

/-- Exactly twelve original physical sites are active for the
first residual, six are quiet, and three of those six are outside
the literal core. Both raw masks and all origin types are included. -/
theorem CyclicActualHeadFrame.rank_two_exact_physical_census
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) :
    (Finset.univ.filter (fun i=>firstSeed A b i≠0)).card=12 ∧
      (physicalZeroSites (firstSeed A b)).card=6 ∧
      (originalCyclicQuietOffCoreSites A b).card=3 := by
  obtain ⟨R,H,T⟩ := M.rank_two_paid_quartic strict ho f6 nonaligned noEigen escape
  let g := firstSeed A b
  let a := cyclicInternalNullWeights A b
  let Z := physicalZeroSites g
  let C := physicalZeroSites a
  let Q := originalCyclicQuietOffCoreSites A b
  have rE : WidthTreeRank A 6=13 := by rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have enough := M.rank_two_active_offsets_ge_twelve strict ho f6 nonaligned noEigen escape
  have rangeRank := weightedBand_rank (nodes A) g 7 (by dsimp [g]; omega)
  have null := actual_minimum_cyclic_residual_null_space strict ho f6 nonaligned noEigen escape
  have add := weighted_image_add_ghost_rank g (treeSpace A 6)
  rw [M.rank_two_sixth_weighted_band ho T,rangeRank,inf_eq_right.mpr null,
    finrank_ghostSpace_eq_card] at add
  change 7+Z.card=WidthTreeRank A 6 at add
  have quiet : Z.card=6 := by omega
  have activeSum : Z.card+(Finset.univ.filter (fun i=>g i≠0)).card=18 := by
    simpa only [Z,physicalZeroSites,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin 18))) (fun i=>g i=0))
  have split : Z=C∪Q := by
    ext i
    simp only [Z,C,Q,Finset.mem_union,mem_physicalZeroSites,mem_originalCyclicQuietOffCoreSites]
    constructor
    · intro gi
      by_cases ai : a i=0
      · exact Or.inl ai
      · exact Or.inr ⟨gi,ai⟩
    · rintro (ai|⟨gi,_⟩)
      · exact ((cyclic_internal_null_weights_zero i).mp ai).2.2
      · exact gi
  have disj : Disjoint C Q := by
    apply Finset.disjoint_left.mpr
    intro i ci qi
    exact ((mem_originalCyclicQuietOffCoreSites i).mp qi).2 (mem_physicalZeroSites.mp ci)
  have core : C.card=finrank K U := by
    rw [M.physicalCore]
    exact (finrank_ghostSpace_eq_card a).symm
  have rk := M.head.rank
  have q3 : Q.card=3 := by
    have z := congrArg Finset.card split
    rw [Finset.card_union_of_disjoint disj] at z
    omega
  have active : (Finset.univ.filter (fun i=>g i≠0)).card=12 := by omega
  exact ⟨active,quiet,q3⟩

#print axioms actual_minimum_cyclic_residual_null_space
#print axioms CyclicActualHeadFrame.rank_two_sixth_weighted_band
#print axioms CyclicActualHeadFrame.rank_two_exact_physical_census

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
