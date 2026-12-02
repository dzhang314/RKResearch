module

public import ERK12WidthEighteenCyclicCubicActiveCensus

@[expose] public section

/-! # Original dormant living clocks in the common cubic profile -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint NativeMoments
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def originalCyclicDormantSites (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    Finset (Fin 18) := Finset.univ.filter (fun i=>b i≠0 ∧ firstSeed A b i=0)

@[simp] theorem mem_originalCyclicDormantSites (i : Fin 18) :
    i∈originalCyclicDormantSites A b ↔ b i≠0 ∧ firstSeed A b i=0 := by
  simp [originalCyclicDormantSites]

def originalCyclicDormantClocks (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    Finset K := (originalCyclicDormantSites A b).image (nodes A)

/-- The scalar polynomial times the actual dormant nodal hull
has all the original unit moments allowed by the ordinary and
first-residual grades. This identity is pointwise before summing. -/
theorem CyclicPaidCubicProfile.dormant_hull_moments
    (ho : HasOrder 12 A b) {r : ℕ} {U : Submodule K (Fin 18→K)} {w v : Fin 18→K}
    {P H : K[X]} (T : CyclicPaidCubicProfile A b r U w v P H)
    (k : ℕ) (pay : k+(originalCyclicDormantClocks A b).card≤8) :
    (primitive (X^k*(P*nodalHull (originalCyclicDormantClocks A b)))).eval 1=0 := by
  let S := originalCyclicDormantClocks A b
  let J := X^k*nodalHull S
  have degJ : J.natDegree≤8 :=
    (natDegree_mul_le_of_le (by rw [natDegree_X_pow] : (X^k:K[X]).natDegree≤k)
      (by rw [natDegree_nodalHull] : (nodalHull S).natDegree≤S.card)).trans pay
  have dP : (P*J).natDegree≤11 := natDegree_mul_le_of_le T.cubic degJ
  have dH : (H*J).natDegree≤10 := natDegree_mul_le_of_le T.quadratic degJ
  have ordinary : row b (evalNodes A (P*J))=(primitive (P*J)).eval 1 := by
    have z := probe_evalNodes ho (P*J) 0 (by omega)
    simpa only [probe,pow_zero,mul_one,one_mul] using z
  have residual := mem_annih.mp (reflectedStageRow_annih ho 10 0 (by decide)) _
    (evalNodes_mem_treeSpace A (H*J) dH)
  change row (firstSeed A b) (evalNodes A (H*J))=0 at residual
  have pointwise : row b (evalNodes A (P*J))=row (firstSeed A b) (evalNodes A (H*J)) := by
    simp only [row_apply,dotProduct,evalNodes_apply,eval_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases gi : firstSeed A b i=0
    · rw [gi,zero_mul]
      by_cases bi : b i=0
      · rw [bi,zero_mul]
      · have si : nodes A i∈S := Finset.mem_image.mpr
          ⟨i,(mem_originalCyclicDormantSites i).mpr ⟨bi,gi⟩,rfl⟩
        have j0 : J.eval (nodes A i)=0 := by
          change (X^k*nodalHull S).eval (nodes A i)=0
          rw [eval_mul,nodalHull_eval_of_mem si,mul_zero]
        rw [j0,mul_zero,mul_zero]
    · calc
        b i*(P.eval (nodes A i)*J.eval (nodes A i)) =
            (b i*v i)*J.eval (nodes A i) := by rw [T.active i gi]; ring
        _ = (firstSeed A b i*H.eval (nodes A i))*J.eval (nodes A i) := by rw [T.weighted]
        _ = firstSeed A b i*(H.eval (nodes A i)*J.eval (nodes A i)) := by ring
  rw [show X^k*(P*nodalHull S)=P*J by dsimp [J]; ring]
  exact ordinary.symm.trans (pointwise.trans residual)

/-- Actual dormant living sites have distinct numerical clocks.
The output weight and first residual are tested at the same
original physical coordinate, never as pooled totals. -/
theorem CyclicActualHeadFrame.dormant_clocks_card_eq_sites
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) :
    (originalCyclicDormantClocks A b).card=(originalCyclicDormantSites A b).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  obtain ⟨ib,ig⟩ := (mem_originalCyclicDormantSites i).mp hi
  obtain ⟨jb,jg⟩ := (mem_originalCyclicDormantSites j).mp hj
  have ioff : cyclicInternalNullWeights A b i≠0 :=
    fun h=>ib ((cyclic_internal_null_weights_zero i).mp h).2.1
  have joff : cyclicInternalNullWeights A b j≠0 :=
    fun h=>jb ((cyclic_internal_null_weights_zero j).mp h).2.1
  exact M.off_core_head_zero_clock_injective strict ho f6 nonaligned noEigen escape
    ioff joff (M.dormant_head_zero ib ig) (M.dormant_head_zero jb jg) eq

/-- At both higher common cubic head lengths there are at least
three dormant living clocks. The upper limit is the length plus one;
an original quiet raw origin reduces it by one, since the origin
belongs neither to the counted core nor to the dormant living sites. -/
theorem CyclicActualHeadFrame.dormant_cubic_site_bounds
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} (r4 : r≤4) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→K} {P H : K[X]} (T : CyclicPaidCubicProfile A b r U w v P H) :
    3≤(originalCyclicDormantClocks A b).card ∧
    (originalCyclicDormantClocks A b).card≤r+1 ∧
    (b 0=0 → firstSeed A b 0=0 → (originalCyclicDormantClocks A b).card≤r) := by
  let S := originalCyclicDormantClocks A b
  let B := originalCyclicDormantSites A b
  let C := physicalZeroSites (cyclicInternalNullWeights A b)
  let G : Finset (Fin 18) := Finset.univ.filter (fun i=>firstSeed A b i≠0)
  let D := G∪(C∪B)
  have rS : S.card=B.card :=
    M.dormant_clocks_card_eq_sites strict ho f6 nonaligned noEigen escape
  have rC : C.card=finrank K U := by
    rw [M.physicalCore]
    exact (finrank_ghostSpace_eq_card (cyclicInternalNullWeights A b)).symm
  have rG : 12≤G.card := (M.paid_cubic_twelve_active_clocks
    strict ho f6 nonaligned noEigen escape r4 T).trans Finset.card_image_le
  have noC_B : Disjoint C B := Finset.disjoint_left.mpr (fun i ci bi=>
    ((mem_originalCyclicDormantSites i).mp bi).1
      ((cyclic_internal_null_weights_zero i).mp (mem_physicalZeroSites.mp ci)).2.1)
  have noG_CB : Disjoint G (C∪B) := by
    apply Finset.disjoint_left.mpr
    intro i gi atCB
    have liveHere := (Finset.mem_filter.mp gi).2
    rcases Finset.mem_union.mp atCB with ci|bi
    · exact liveHere ((cyclic_internal_null_weights_zero i).mp (mem_physicalZeroSites.mp ci)).2.2
    · exact liveHere ((mem_originalCyclicDormantSites i).mp bi).2
  have rD : D.card=G.card+C.card+B.card := by
    change (G∪(C∪B)).card=_
    rw [Finset.card_union_of_disjoint noG_CB,Finset.card_union_of_disjoint noC_B]
    omega
  have cap (E : Finset (Fin 18)) : E.card≤18 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ E)
  have early := M.head.rank
  refine ⟨?_,by change S.card≤r+1; have := cap D; omega,?_⟩
  · change 3≤S.card
    by_contra! few
    obtain ⟨i,gi,vi⟩ := M.pure_noncore_has_active_value strict
      (zeroSpace_mono A (by decide) T.quartic) T.outside
    have nonzero : P≠0 := by intro h; exact vi (by rw [T.active i gi,h,eval_zero])
    apply mul_ne_zero nonzero (monic_nodalHull S).ne_zero
    have hullDegree : (nodalHull S).natDegree≤2 := by rw [natDegree_nodalHull]; omega
    have degree : (P*nodalHull S).natDegree≤5 := natDegree_mul_le_of_le T.cubic hullDegree
    apply primitive_shifted_marks_detect_at degree (z:=1) one_ne_zero 0
    intro k
    have hk := k.isLt
    simpa only [Nat.zero_add] using T.dormant_hull_moments ho k.val (by change k.val+S.card≤8; omega)
  · intro b0 g0
    change S.card≤r
    have outside : (0:Fin 18)∉D := by
      simp [D,G,C,B,b0,g0]
    have inj := cap (insert (0:Fin 18) D)
    rw [Finset.card_insert_of_notMem outside] at inj
    omega

#print axioms CyclicPaidCubicProfile.dormant_hull_moments
#print axioms CyclicActualHeadFrame.dormant_clocks_card_eq_sites
#print axioms CyclicActualHeadFrame.dormant_cubic_site_bounds

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
