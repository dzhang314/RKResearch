module

public import RKCert.ReviewedNative.CyclicFifthReflection14
public import RKCert.ReviewedNative.DIRKLiveGradeSevenCut

import RKCert.ReviewedNative.DIRKPrefixHermite
import RKCert.ReviewedNative.ReverseClockGain
import RKCert.ReviewedNative.Chronological.WordRankStep
import RKCert.NodalPrimitive
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Invariant clock witnesses for automatic cyclic fifths

An invariant hyperplane of the common sixth, or an invariant carrier
containing both fifths but missing some sixth, rules out a fourth
dimension in either fifth.
-/

namespace RKResearch.Certified.Graded.MixedLow

open RKResearch Reverse Module Polynomial RKCert.Endpoint
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {A : Matrix (Fin 20) (Fin 20) K} {b : Fin 20 → K}

private structure FifthBand (X : Module.End K (Fin 20 → K))
    (V H : Submodule K (Fin 20 → K)) : Prop where
  low : 3 ≤ finrank K V
  high : finrank K V ≤ 4
  inside : V ≤ H
  step : V.map X ≤ H
  rankFourVeto : finrank K V = 4 → ¬ V.map X ≤ V

private theorem dirk_live_fifth_bands
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (cut : WidthTwentyDirkLiveCut A b) :
    FifthBand (diag (nodes A)) (acWordZeroSpace A 5) (zeroSpace A 6) ∧
    FifthBand (diag (nodes A)) (acWordZeroSpace (normalizedReflection A b) 5) (zeroSpace A 6) := by
  let T := normalizedReflection A b
  have hw : HasACWordOrder 14 A b := fun t _ => ho t
  have align := (dirk_primitiveBack_one_zero cut.rearSecond).1
  have Caff : nodes A = 1 - nodes T := by
    rw [show nodes T = 1 - nodes A from normalizedReflection_nodes A b live align, sub_sub_cancel]
  have frontLo : 3 ≤ finrank K (acWordZeroSpace A 5) := by
    have e := dirk_acWord_forward_rank tri hw (q:=5) (by decide) (by decide)
    omega
  have rearLo : 3 ≤ finrank K (primitiveBack A b 4) := by
    have e := dirk_primitiveBack_rank_gain tri ho (r:=1) (n:=4) (by decide) (by decide) (by decide)
    omega
  obtain ⟨frontStep,rearStep⟩ := hw.two_sided_rank_step (e:=0) (k:=1) (d:=2) (n:=4)
    (by decide) (fun _ _ lt => tri lt) (by decide) (by decide) (by decide)
    (by decide) (Or.inl (by decide))
  change finrank K (acWordZeroSpace A 5)+1 ≤ finrank K (acWordZeroSpace A 6) at frontStep
  change finrank K (primitiveBack A b 4)+1 ≤ finrank K (primitiveBack A b 5) at rearStep
  have frontHi : finrank K (acWordZeroSpace A 5) ≤ 4 := by have := cut.frontSix; omega
  have rearHi : finrank K (primitiveBack A b 4) ≤ 4 := by have := cut.rearSix; omega
  have rearRank : finrank K (acWordZeroSpace T 5) = finrank K (primitiveBack A b 4) :=
    finrank_normalizedReflection_acWordZeroSpace_eq ho live align 5 (by decide)
  have quiet : acWordZeroSpace A 2 = ⊥ := Submodule.finrank_eq_zero.mp cut.frontSecond
  have same5 : zeroSpace A 5 = acWordZeroSpace A 5 :=
    zeroSpace_eq_acWordZeroSpace_before_double ho (r:=3) quiet (by decide) (by decide)
  have forwardSix := acWordZeroSpace_le_rooted A 6
  refine ⟨⟨frontLo,frontHi,(acWordZeroSpace_mono A (by decide)).trans forwardSix,?_,?_⟩,
    ⟨rearRank.symm ▸ rearLo,rearRank.symm ▸ rearHi,?_,?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact forwardSix (diag_acWordZeroSpace A 5 hx)
  · intro dim inv
    have gain := dirk_forward_invariant_outgoing (j:=5) tri ho (by decide) (acWordZeroSpace A 5)
      same5.ge (fun _ hx => inv (Submodule.mem_map_of_mem hx))
    change finrank K (acWordZeroSpace A 5)+2 ≤ finrank K (zeroSpace A 6) at gain
    have right : finrank K (zeroSpace A 6) = 5 := cut.rootedSix
    omega
  · rw [cut.sixthAgreement]
    exact acWordZeroSpace_mono T (by decide)
  · rw [cut.sixthAgreement]
    rintro _ ⟨x,hx,rfl⟩
    have e : diag (nodes A) x = x - diag (nodes T) x := by
      funext i
      rw [Caff]
      simp [sub_mul]
    rw [e]
    exact (acWordZeroSpace T 6).sub_mem (acWordZeroSpace_mono T (by decide) hx)
      (diag_acWordZeroSpace T 5 hx)
  · intro dim inv
    have mapped : (acWordZeroSpace T 5).map (diag b) = primitiveBack A b 4 :=
      map_normalizedReflection_acWordZeroSpace_eq_of_order ho live align 5 (by decide)
    have invBack : (primitiveBack A b 4).map (diag (reflectedClock A)) ≤ primitiveBack A b 4 := by
      rw [←mapped]
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      have moved : diag (nodes A) x ∈ acWordZeroSpace T 5 :=
        inv (Submodule.mem_map_of_mem hx)
      refine ⟨x-diag (nodes A) x,(acWordZeroSpace T 5).sub_mem hx moved,?_⟩
      funext i
      simp only [diag_apply, Pi.sub_apply, reflectedClock, sub_mul, Pi.one_apply, one_mul]
      ring
    have gain := dirk_reverse_clock_invariant_outgoing tri ho 4 (by decide) invBack
    change finrank K (primitiveBack A b 4)+2 ≤ finrank K (primitiveBack A b 5) at gain
    have right : finrank K (primitiveBack A b 5) = 5 := cut.rearSix
    have left : finrank K (primitiveBack A b 4) = 4 := rearRank ▸ dim
    omega

omit [CharZero K] in
private theorem rank_three_of_clock_witness {X : Module.End K (Fin 20→K)}
    {V H W : Submodule K (Fin 20→K)} (band : FifthBand X V H) (cap : finrank K H = 5)
    (noInvariant : ¬ H.map X ≤ H) (inv : W.map X ≤ W)
    (claim : (W ≤ H ∧ finrank K W = 4) ∨ (V ≤ W ∧ ¬ H ≤ W)) :
    finrank K V = 3 := by
  have lo := band.low
  have hi := band.high
  by_contra neq
  have four : finrank K V = 4 := by omega
  have veto := band.rankFourVeto four
  rcases claim with ⟨inSix,rankW⟩ | ⟨inCarrier,miss⟩
  · have nle : ¬ W ≤ V := by
      intro le
      have e : W = V := Submodule.eq_of_le_of_finrank_le le (by omega)
      exact veto (e ▸ inv)
    have strict : V < V ⊔ W := lt_of_le_not_ge le_sup_left (fun le => nle (le_sup_right.trans le))
    have gt := Submodule.finrank_lt_finrank_of_lt strict
    have whole : V ⊔ W = H := Submodule.eq_of_le_of_finrank_le (sup_le band.inside inSix) (by omega)
    apply noInvariant
    rw [show H.map X = (V ⊔ W).map X by rw [whole],Submodule.map_sup]
    exact sup_le band.step (inv.trans inSix)
  · have strict : V < V ⊔ V.map X :=
      lt_of_le_not_ge le_sup_left (fun le => veto (le_sup_right.trans le))
    have gt := Submodule.finrank_lt_finrank_of_lt strict
    have whole : V ⊔ V.map X = H :=
      Submodule.eq_of_le_of_finrank_le (sup_le band.inside band.step) (by omega)
    exact miss (whole ▸ sup_le inCarrier ((Submodule.map_mono inCarrier).trans inv))

/-- The common actual sixth cannot be invariant or have an invariant
hyperplane once either candidate fifth has rank four. Alternatively an
invariant containing bank forces a rank-four fifth's first clock
enlargement to stay in that bank. No numerical clock count is presupposed. -/
theorem widthTwenty_cyclicFifth_ranks_of_invariant_witness
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (W : Submodule K (Fin 20 → K)) (inv : W.map (diag (nodes A)) ≤ W)
    (witness : (W ≤ zeroSpace A 6 ∧ finrank K W = 4) ∨
      (acWordZeroSpace A 5 ≤ W ∧ acWordZeroSpace (normalizedReflection A b) 5 ≤ W ∧
        ¬ zeroSpace A 6 ≤ W)) :
    finrank K (acWordZeroSpace A 5) = 3 ∧ finrank K (reverseWordDefect A b 5) = 3 := by
  have cut := widthTwenty_dirkLiveCut ho tri live
  have align := (dirk_primitiveBack_one_zero cut.rearSecond).1
  obtain ⟨front,rear⟩ := dirk_live_fifth_bands ho tri live cut
  have veto : ¬ (zeroSpace A 6).map (diag (nodes A)) ≤ zeroSpace A 6 := by
    intro invariant
    have gain := dirk_forward_invariant_outgoing (j:=6) tri ho (by decide) (zeroSpace A 6)
      le_rfl (fun _ hx => invariant (Submodule.mem_map_of_mem hx))
    change finrank K (zeroSpace A 6)+3 ≤ finrank K (zeroSpace A 7) at gain
    have h6 : finrank K (zeroSpace A 6) = 5 := cut.rootedSix
    have h7 : finrank K (zeroSpace A 7) = 7 := cut.frontPureSeven
    omega
  rw [←finrank_normalizedReflection_acWordZeroSpace_eq ho live align 5 (by decide)]
  exact ⟨rank_three_of_clock_witness front cut.rootedSix veto inv
      (witness.imp id (fun h => ⟨h.1,h.2.2⟩)),
    rank_three_of_clock_witness rear cut.rootedSix veto inv
      (witness.imp id (fun h => ⟨h.2.1,h.2.2⟩))⟩

/-- Ordinary reflection for a live real/characteristic-zero width-twenty
tableau once an actual invariant clock witness pays the two cyclic fifths. -/
theorem widthTwenty_cyclicFifth_reflectedDirk_of_invariant_witness
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (W : Submodule K (Fin 20 → K)) (inv : W.map (diag (nodes A)) ≤ W)
    (witness : (W ≤ zeroSpace A 6 ∧ finrank K W = 4) ∨
      (acWordZeroSpace A 5 ≤ W ∧ acWordZeroSpace (normalizedReflection A b) 5 ≤ W ∧
        ¬ zeroSpace A 6 ≤ W))
    (pick : Fin 3 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (cubicReads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0) :
    ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular ∧
      HasOrder 14 ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.revPerm) := by
  obtain ⟨f,r⟩ := widthTwenty_cyclicFifth_ranks_of_invariant_witness ho tri live W inv witness
  exact widthTwenty_cyclicFifth_reflectedDirk ho tri live f r pick different cubicReads

/-- Four distinct clocks with true cubic support span an invariant
rank-four hyperplane of the common sixth. Other physical rows, including
any repeated or numerical-zero rows, need not be deleted. -/
theorem widthTwenty_cyclicFifth_ranks_of_four_cubic_labels
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (pick : Fin 4 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (reads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0)
    (cover : ∀ i, monomialStageDefect A 2 i ≠ 0 → ∃ j, nodes A (pick j) = nodes A i) :
    finrank K (acWordZeroSpace A 5) = 3 ∧ finrank K (reverseWordDefect A b 5) = 3 := by
  classical
  let d := monomialStageDefect A 2
  let E := (weightedEval (nodes A) d).comp (ofFn 4)
  let W := E.range
  have rep (q : Fin 4 → K) :
      E q = Fintype.linearCombination K (fun j : Fin 4 => nodes A ^ j.val * d) q := by
    funext i
    simp [E,ofFn_eq_sum_monomial,eval_finsetSum,Fintype.linearCombination_apply,
      Finset.sum_mul,mul_assoc]
  have indep := clockPowers_independent_of_reads (x:=nodes A) (d:=d) (by decide) pick different reads
  have inj : Function.Injective E := by
    intro a z eq
    rw [rep,rep] at eq
    exact (linearIndependent_iff_injective_fintypeLinearCombination.mp indep) eq
  have dim : finrank K W = 4 := by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun]
  have pow (j : ℕ) : nodes A ^ j * d ∈ acWordZeroSpace A (3+j) := by
    induction j with
    | zero => simpa using monomialStageDefect_mem_acWordZeroSpace A 2
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact diag_acWordZeroSpace A (3+j) ih
  have inside : W ≤ zeroSpace A 6 := by
    rintro _ ⟨q,rfl⟩
    apply acWordZeroSpace_le_rooted A 6
    rw [rep,Fintype.linearCombination_apply]
    exact (acWordZeroSpace A 6).sum_mem fun j _ =>
      (acWordZeroSpace A 6).smul_mem _ (acWordZeroSpace_mono A (by have := j.isLt; omega) (pow j.val))
  let S := Finset.univ.image (nodes A ∘ pick)
  let H := nodalHull S
  have hdeg : H.natDegree = 4 := by
    rw [natDegree_nodalHull,Finset.card_image_of_injective _ different,Finset.card_univ,Fintype.card_fin]
  have n1 : H ≠ 1 := by
    intro e
    rw [e,natDegree_one] at hdeg
    omega
  have inv : W.map (diag (nodes A)) ≤ W := by
    rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
    let Q := (X * ofFn 4 q) %ₘ H
    have deg : Q.natDegree < 4 := hdeg ▸ natDegree_modByMonic_lt _ (monic_nodalHull S) n1
    refine ⟨toFn 4 Q,?_⟩
    funext i
    simp only [E,LinearMap.comp_apply,weightedEval_apply,diag_apply]
    rw [ofFn_comp_toFn_eq_id_of_natDegree_lt deg]
    by_cases hi : d i=0
    · simp [hi]
    · obtain ⟨j,hj⟩ := cover i hi
      have atRoot : H.eval (nodes A i)=0 :=
        nodalHull_eval_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
      simp [Q,modByMonic_eq_sub_mul_div,atRoot,mul_assoc]
  exact widthTwenty_cyclicFifth_ranks_of_invariant_witness ho tri live W inv (Or.inl ⟨inside,dim⟩)

/-- The three-read premise of the original reflection theorem is automatic
when the entire actual cubic support is exactly these four clocks. -/
theorem widthTwenty_cyclicFifth_reflectedDirk_of_four_cubic_labels
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (pick : Fin 4 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (reads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0)
    (cover : ∀ i, monomialStageDefect A 2 i ≠ 0 → ∃ j, nodes A (pick j) = nodes A i) :
    ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular ∧
      HasOrder 14 ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.revPerm) := by
  obtain ⟨f,r⟩ := widthTwenty_cyclicFifth_ranks_of_four_cubic_labels ho tri live pick different reads cover
  exact widthTwenty_cyclicFifth_reflectedDirk ho tri live f r (pick ∘ Fin.castLE (by decide))
    (different.comp (Fin.castLE_injective (by decide))) (fun i => reads _)

/-- The actual weighted sum on a numerical-clock fibre. This is not a
single weight, and includes all repeated or cancelling copies. -/
noncomputable def dirkWeightedClockPool (A : Matrix (Fin 20) (Fin 20) K)
    (b : Fin 20 → K) (a : K) : (Fin 20 → K) →ₗ[K] K := by
  classical
  exact row (fun i => if nodes A i=a then b i else 0)

omit [CharZero K] in
private theorem dirkWeightedClockPool_apply (a : K) (v : Fin 20 → K) :
    dirkWeightedClockPool A b a v =
      (by classical exact ∑ i, (if nodes A i=a then b i else 0) * v i) := by
  classical
  rfl

omit [CharZero K] in
private theorem pool_zero_of_nine_moments (S : Finset K) (cover : ∀ i, nodes A i ∈ S)
    (small : S.card ≤ 9) (v : Fin 20 → K)
    (moments : ∀ k ≤ 8, probe A b k v = 0) (a : K) :
    dirkWeightedClockPool A b a v = 0 := by
  classical
  by_cases ha : a∈S
  · let H := nodalHull (S.erase a)
    have deg : H.natDegree < 9 := by
      rw [natDegree_nodalHull,Finset.card_erase_of_mem ha]
      omega
    let P := (row (b*v)).comp (weightedEval (nodes A) 1)
    have mono (k : ℕ) (c : K) : P (monomial k c) = c * probe A b k v := by
      simp only [P,LinearMap.comp_apply,probe,row_apply,dotProduct,weightedEval_apply,
        Pi.mul_apply,Pi.one_apply,mul_one,eval_monomial,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have vanish : P H = 0 := by
      rw [←ofFn_comp_toFn_eq_id_of_natDegree_lt deg,ofFn_eq_sum_monomial,map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [mono,moments j.val (by have := j.isLt; omega),mul_zero]
    have value : P H = H.eval a * dirkWeightedClockPool A b a v := by
      rw [dirkWeightedClockPool_apply]
      simp only [P,LinearMap.comp_apply,row_apply,dotProduct,weightedEval_apply,
        Pi.mul_apply,Pi.one_apply,mul_one,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : nodes A i=a
      · simp only [hi,ite_true]
        ring
      · have h := nodalHull_eval_of_mem (Finset.mem_erase.mpr ⟨hi,cover i⟩)
        simp [hi,H,h]
    have nonzero : H.eval a ≠ 0 := by
      change (nodalHull (S.erase a)).eval a ≠ 0
      rw [nodalHull,eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro x hx
      simpa only [eval_sub,eval_X,eval_C] using
        sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hx).1)
    rw [value] at vanish
    exact (mul_eq_zero.mp vanish).resolve_left nonzero
  · rw [dirkWeightedClockPool_apply]
    apply Finset.sum_eq_zero
    intro i _
    have e : nodes A i≠a := fun eq => ha (eq ▸ cover i)
    simp [e]

/-- All actual weighted clock pools of both fifths vanish when there are
at most nine clocks; a genuine sixth escaping any one of those pools
pays both cyclic ranks. No positivity of the output weights is used. -/
theorem widthTwenty_cyclicFifth_ranks_of_nine_clocks_and_leak
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (S : Finset K) (cover : ∀ i, nodes A i ∈ S) (small : S.card ≤ 9)
    {v : Fin 20 → K} (six : v∈zeroSpace A 6) {a : K} (leak : dirkWeightedClockPool A b a v ≠ 0) :
    finrank K (acWordZeroSpace A 5) = 3 ∧ finrank K (reverseWordDefect A b 5) = 3 := by
  let W := ⨅ a : K, (dirkWeightedClockPool A b a).ker
  have cut := widthTwenty_dirkLiveCut ho tri live
  have align := (dirk_primitiveBack_one_zero cut.rearSecond).1
  have hw : HasACWordOrder 14 A b := fun t _ => ho t
  have front : acWordZeroSpace A 5 ≤ W := by
    intro u hu
    simp only [W,Submodule.mem_iInf,LinearMap.mem_ker]
    intro a
    apply pool_zero_of_nine_moments S cover small u _ a
    intro k hk
    exact LinearMap.mem_ker.mp (hw.zeroSpace_le_probe_ker (by omega : k+5+1≤14) hu)
  have rear : acWordZeroSpace (normalizedReflection A b) 5 ≤ W := by
    intro u hu
    simp only [W,Submodule.mem_iInf,LinearMap.mem_ker]
    intro a
    apply pool_zero_of_nine_moments S cover small u _ a
    intro k hk
    have mapped : (acWordZeroSpace (normalizedReflection A b) 5).map (diag b) =
        primitiveBack A b 4 := map_normalizedReflection_acWordZeroSpace_eq_of_order ho live align 5 (by decide)
    have raw : diag b u∈primitiveBack A b 4 := by
      rw [←mapped]
      exact Submodule.mem_map_of_mem hu
    have stage := coeffEval_mem_treeSpace A 8 (Pi.single ⟨k,by omega⟩ 1)
    rw [coeffEval_single] at stage
    have test := mem_annih.mp (primitiveBack_annih ho 8 4 (by decide) raw) _ stage
    simpa only [probe,row_apply,dotProduct,diag_apply,normTree_clockTree,
      Pi.mul_apply,Pi.pow_apply,mul_assoc,mul_left_comm,mul_comm] using test
  have inv : W.map (diag (nodes A)) ≤ W := by
    rintro _ ⟨u,hu,rfl⟩
    have hu' (a : K) : dirkWeightedClockPool A b a u = 0 := by
      have inc : W ≤ (dirkWeightedClockPool A b a).ker := iInf_le _ a
      exact LinearMap.mem_ker.mp (inc hu)
    simp only [W,Submodule.mem_iInf,LinearMap.mem_ker]
    intro a
    classical
    calc
      dirkWeightedClockPool A b a (diag (nodes A) u) =
          a * dirkWeightedClockPool A b a u := by
        rw [dirkWeightedClockPool_apply,dirkWeightedClockPool_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : nodes A i=a
        · simp only [hi,diag_apply,ite_true]
          ring
        · simp [hi]
      _ = 0 := by rw [hu' a,mul_zero]
  have miss : ¬ zeroSpace A 6 ≤ W := by
    intro le
    have inc : W ≤ (dirkWeightedClockPool A b a).ker := iInf_le _ a
    exact leak (LinearMap.mem_ker.mp (inc (le six)))
  exact widthTwenty_cyclicFifth_ranks_of_invariant_witness ho tri live W inv (Or.inr ⟨front,rear,miss⟩)

/-- Ordinary reflection from the actual nonzero sixth pool at at most
nine clocks and three distinct true cubic reads. -/
theorem widthTwenty_cyclicFifth_reflectedDirk_of_nine_clocks_and_leak
    (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular) (live : ∀ i, b i ≠ 0)
    (S : Finset K) (cover : ∀ i, nodes A i ∈ S) (small : S.card ≤ 9)
    {v : Fin 20 → K} (six : v∈zeroSpace A 6) {a : K} (leak : dirkWeightedClockPool A b a v ≠ 0)
    (pick : Fin 3 → Fin 20) (different : Function.Injective (nodes A ∘ pick))
    (reads : ∀ i, monomialStageDefect A 2 (pick i) ≠ 0) :
    ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm).IsLowerTriangular ∧
      HasOrder 14 ((normalizedReflection A b).submatrix Fin.revPerm Fin.revPerm) (b ∘ Fin.revPerm) := by
  obtain ⟨f,r⟩ := widthTwenty_cyclicFifth_ranks_of_nine_clocks_and_leak ho tri live S cover small six leak
  exact widthTwenty_cyclicFifth_reflectedDirk ho tri live f r pick different reads

end RKResearch.Certified.Graded.MixedLow
