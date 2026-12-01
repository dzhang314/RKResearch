module
public import ERK12WidthEighteenMinimumLiteralRawEightInternalDual
public import ERK12WidthEighteenMinimumLiteralRawEightFullMultiplier
public import ERK12WidthEighteenMinimumLiteralRawEightPenultimate
public import RKCert.ReviewedNative.GradedProducts

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The complete degree-three multiplier band of the original
quadratic row pairs exactly with its grade-nine rooted payment.
In particular this payment does not assume primitive rank four. -/
theorem original_quadratic_grade_six_multiplier_band (ho : HasOrder 12 A b) :
    weightedBand (reflectedClock A) (quadraticSeed A b) 4≤annih (treeSpace A 6) := by
  intro w hw
  obtain ⟨P,pd,rfl⟩ := mem_weightedBand.mp hw
  have degree : P.natDegree≤3 := by
    by_cases z : P=0
    · simp [z]
    rw [degree_eq_natDegree z] at pd
    have d : P.natDegree<4 := by exact_mod_cast pd
    omega
  let Y : K[X] := 1-X
  have ydeg : Y.natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
  have comp : (P.comp Y).natDegree≤3 := by
    apply natDegree_comp_le.trans
    simpa only [Nat.mul_one] using Nat.mul_le_mul degree ydeg
  have mass : quadraticSeed A b∈annih (treeSpace A 9) :=
    reflectedStageRow_annih ho 9 1 (by decide)
  apply mem_annih.mpr
  intro v hv
  have product : evalNodes A (P.comp Y)*v∈treeSpace A 9 :=
    treeSpace_mul (evalNodes_mem_treeSpace A _ comp) hv
  calc
    row (weightedEval (reflectedClock A) (quadraticSeed A b) P) v =
        row (quadraticSeed A b) (evalNodes A (P.comp Y)*v) := by
      simp only [row_apply,dotProduct,weightedEval_apply,Pi.mul_apply,evalNodes_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Y,eval_comp,eval_sub,eval_one,eval_X,reflectedClock,Pi.sub_apply,Pi.one_apply]
      ac_rfl
    _=0 := mem_annih.mp mass _ product

private theorem invariant_codim_one_clock_payment
    {c : Fin 18→K} {W U : Submodule K (Fin 18→K)}
    (UW : U≤W) (rank : finrank K W=finrank K U+1)
    (stable : U.map (diag c)≤U) (unstable : ¬W.map (diag c)≤W)
    {v : Fin 18→K} (vW : v∈W) (cvW : diag c v∈W) :
    v∈U := by
  by_contra bad
  have spanW : (K ∙ v)≤W := (Submodule.span_singleton_le_iff_mem ..).mpr vW
  have big : U⊔(K ∙ v)=W := Submodule.eq_of_le_of_finrank_le (sup_le UW spanW)
    (by rw [Submodule.finrank_sup_span_singleton bad,rank])
  apply unstable
  rw [←big,Submodule.map_sup]
  apply sup_le (stable.trans (le_sup_left : U≤U⊔(K ∙ v)))
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [map_smul]
  rw [big]
  exact W.smul_mem s cvW

variable [CharZero K]

/-- At an allowed singleton penultimate clock, the nonzero actual
quadratic seed must have an internal raw peer at that clock. Its
clock block adds one dimension to the invariant allowed dual and
saturates the invariant four-dimensional part of the actual E6
dual. Every other allowed singleton therefore has zero h and
zero A-transpose-h read. -/
theorem actual_minimum_literal_raw_eight_penultimate_mark
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (single : OriginalAllowedClockSingleton A b penultimate18) :
    (∃ i : Fin 18,i≠0 ∧ b i=0 ∧ nodes A i=nodes A penultimate18 ∧ quadraticSeed A b i≠0) ∧
      ∀ q : Fin 18,q≠penultimate18 → (q=0 ∨ b q≠0) →
        OriginalAllowedClockSingleton A b q →
        quadraticSeed A b q=0 ∧ mat A.transpose (quadraticSeed A b) q=0 := by
  classical
  let W := annih (treeSpace A 6)
  let L := minimumLiteralAllowedDual A b
  let y := reflectedClock A
  let h := quadraticSeed A b
  let R := (weightedEval y h).range
  let U := L⊔R
  let m := blockMask y (y penultimate18) h
  have lw : L≤W := inf_le_left
  have lb : L.map (diag y)≤L :=
    actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have ld : finrank K L=3 :=
    (actual_minimum_literal_raw_eight_allowed_dual_ranks strict ho f6 raw eight).1
  have paid := original_quadratic_grade_six_multiplier_band ho
  have few := actual_minimum_literal_raw_eight_h_few_of_paid_band strict ho f6 last axis raw eight paid
  have rw0 : R≤W := by
    change (weightedEval y h).range≤W
    rw [←weightedBand_eq_range _ _ 4 few]
    exact paid
  have rb : R.map (diag y)≤R := by
    rintro _ ⟨v,hv,rfl⟩
    exact weighted_range_clock y h hv
  have wd : finrank K W=5 := by
    have eq := finrank_annih (treeSpace A 6)
    rw [Fintype.card_fin] at eq
    change WidthTreeRank A 6+finrank K W=18 at eq
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6] at eq
    omega
  have unstable : ¬W.map (diag y)≤W :=
    actual_minimum_E6_annihilator_not_clock_invariant strict ho f6
  have uw : U≤W := sup_le lw rw0
  have ub : U.map (diag y)≤U := by
    change (L⊔R).map (diag y)≤L⊔R
    rw [Submodule.map_sup]
    exact sup_le_sup lb rb
  have ud0 : finrank K U<5 := by
    have ne : U≠W := by
      intro equal
      rw [equal] at ub
      exact unstable ub
    rw [←wd]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne uw ne)
  have hR : h∈R := by
    refine ⟨1,?_⟩
    funext i
    simp [weightedEval_apply]
  have mask : MaskInvariant y R :=
    clock_mask_invariant (fun _ hv=>rb (Submodule.mem_map_of_mem hv))
  have mR : m∈R := mask _ _ hR
  have mp : m penultimate18=h penultimate18 := by
    change (if y penultimate18=y penultimate18 then h penultimate18 else 0)=h penultimate18
    rw [ite_eq_left rfl]
  obtain ⟨_,_,_,_,_,hp⟩ :=
    actual_minimum_literal_raw_eight_penultimate_seed strict ho f6 last axis raw eight
  have mNot : m∉L := by
    intro inside
    have read := original_allowed_singleton_read_zero lb single inside
    exact hp (mp.symm.trans read)
  have small : L⊔(K ∙ m)≤U :=
    sup_le_sup le_rfl ((Submodule.span_singleton_le_iff_mem ..).mpr mR)
  have sd : finrank K (L⊔(K ∙ m) : Submodule K (Fin 18→K))=4 := by
    rw [Submodule.finrank_sup_span_singleton mNot,ld]
  have extended : L⊔(K ∙ m)=U := by
    apply Submodule.eq_of_le_of_finrank_le small
    omega
  have ud : finrank K U=4 := by rw [←extended,sd]
  have marked : ∃ i : Fin 18,i≠0 ∧ b i=0 ∧ nodes A i=nodes A penultimate18 ∧ h i≠0 := by
    by_contra absent
    apply mNot
    apply Submodule.mem_inf.mpr
    refine ⟨rw0 mR,mem_ghostSpace.mpr ?_⟩
    intro i
    by_cases zero : minimumInternalMaskWeights b i=0
    · have denied : ¬(i=0 ∨ b i≠0) := by
        intro allow
        exact ((minimum_internal_mask_nonzero_iff b i).mpr allow) zero
      have hi0 : i≠0 := fun eq=>denied (Or.inl eq)
      have bi : b i=0 := by
        by_contra nonzero
        exact denied (Or.inr nonzero)
      by_cases same : y i=y penultimate18
      · have cSame : nodes A i=nodes A penultimate18 := original_clock_eq_of_reflected_eq same
        have hi : h i=0 := by
          by_contra nonzero
          exact absent ⟨i,hi0,bi,cSame,nonzero⟩
        change ghostIndicator (minimumInternalMaskWeights b) i*
          (if y i=y penultimate18 then h i else 0)=0
        rw [ite_eq_left same,hi,mul_zero]
      · change ghostIndicator (minimumInternalMaskWeights b) i*
          (if y i=y penultimate18 then h i else 0)=0
        rw [ite_eq_right same,mul_zero]
    · simp [ghostIndicator,zero]
  have gPaid : mat A.transpose h∈U := by
    let C := monomialCredit A b
    have h1 : h∈adjointFlag A b C 1 :=
      adjointFlag_credit C 0 (monomial_mem_credit (A:=A) (b:=b) 0 1 (by decide))
    have g2 : mat A.transpose h∈adjointFlag A b C 2 :=
      adjointFlag_transpose C 1 (Submodule.mem_map_of_mem h1)
    have yg3 : diag y (mat A.transpose h)∈adjointFlag A b C 3 :=
      adjointFlag_clock C 2 (Submodule.mem_map_of_mem g2)
    exact invariant_codim_one_clock_payment uw (by rw [wd,ud]) ub unstable
      (primitiveBack_annih ho 6 2 (by decide) g2) (primitiveBack_annih ho 6 3 (by decide) yg3)
  refine ⟨marked,?_⟩
  intro q qp allowed singleQ
  have unequal : y q≠y penultimate18 := fun eq=>qp (single q allowed (original_clock_eq_of_reflected_eq eq))
  have mq : m q=0 := by
    change (if y q=y penultimate18 then h q else 0)=0
    rw [ite_eq_right unequal]
  have vanish (v : Fin 18→K) (hv : v∈U) : v q=0 := by
    rw [←extended] at hv
    obtain ⟨l,hl,n,hn,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hn
    have lq := original_allowed_singleton_read_zero lb singleQ hl
    simp [lq,mq]
  exact ⟨vanish h ((le_sup_right : R≤U) hR),vanish _ gPaid⟩

#print axioms original_quadratic_grade_six_multiplier_band
#print axioms actual_minimum_literal_raw_eight_penultimate_mark

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
