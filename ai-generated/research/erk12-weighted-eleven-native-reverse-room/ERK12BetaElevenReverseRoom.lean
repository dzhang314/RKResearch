module
public import ERK12BetaElevenMidpoint
public import RKCert.ReviewedNative.ERKWeightedNineStageFloor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative
open RKResearch FiniteRootedTree Reverse Module
open scoped Matrix FiniteRootedTree
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s m r : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/- These generic reverse lemmas expose the two-seed growth and the exact
raw last-active chronology of `ERKWeightedNineStageFloor`.
There is no shift restriction or ordinary order premise in the lemmas. -/
omit [CharZero K] in
private lemma weightedBack_mono (n : ℕ) : betaBack A b m n ≤ betaBack A b m (n+1) :=
  le_sup_left.trans (le_sup_left.trans le_sup_left)

theorem weightedBack_annih (ho : HasBetaOrder m r A b) (j n : ℕ) (pay : j+n+2≤r) :
    betaBack A b m n≤annih (treeSpace A j) := by
  induction n generalizing j with
  | zero => exact (Submodule.span_singleton_le_iff_mem ..).mpr (betaSeed_annih ho j 0 (by omega))
  | succ n ih =>
    have one := ih (j+1) (by omega)
    change _⊔_⊔_⊔_ ≤ _
    exact sup_le (sup_le (sup_le (ih j (by omega))
      ((Submodule.map_mono one).trans (annih_map_transpose (mat_treeSpace A j))))
      ((Submodule.map_mono one).trans (annih_map_diag (reflectedClock_treeSpace A j))))
      ((Submodule.span_singleton_le_iff_mem ..).mpr (betaSeed_annih ho j 1 (by omega)))

private lemma weightedY_b_nonzero (ho : HasBetaOrder m r A b) (pay : 2≤r) : row (βY A b) 1≠0 := by
  have e := betaProbe_reflect ho .leaf 0 1 (by simpa only [order,PNat.one_coe,Nat.add_zero] using pay)
  have one : normTree A .leaf=(1:Fin (s+1)→K) := by simp [normTree,forestFactorial,Φ]
  rw [one,show ((FiniteRootedTree.leaf.order:ℕ)+0)=1 by rfl,betaRise,betaRise,one_mul] at e
  have same : row (βY A b) (1:Fin (s+1)→K)=reflectedProbe A b 0 1 1 := by
    simp only [row_apply,dotProduct,diag_apply,reflectedProbe,pow_zero,pow_one,mul_one,mul_comm]
  rw [same,e]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  exact div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

omit [CharZero K] in
private lemma weightedSeed_second_exact : betaSeed A b m 1 =
    ((m+2:ℕ):K)•mat A.transpose (βY A b)-βY A (βY A b) := by
  have e1 : reflectedStageWeight A b 1=βY A b := by
    ext i
    simp only [diag_apply,reflectedStageWeight,pow_one,mul_comm]
  have e2 : reflectedStageWeight A b (1+1)=βY A (βY A b) := by
    ext i
    simp only [diag_apply,reflectedStageWeight]
    ring
  rw [betaSeed,e1,e2]

theorem weightedBack_strict (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder m r A b) (n : ℕ) (pay : n+3≤r) : betaBack A b m n < betaBack A b m (n+1) := by
  refine lt_of_le_of_ne (weightedBack_mono n) ?_
  intro eq
  let U := betaBack A b m n
  let c : K := ((m+2:ℕ):K)/2
  let N := c • mat A.transpose
  have NC : Causal Fin.revPerm N := by
    intro i v h
    change c * mat A.transpose v i=0
    rw [causal_transpose ha i v h,mul_zero]
  have tr (v : Fin (s+1)→K) (hv : v∈U) : mat A.transpose v∈U := by
    change mat A.transpose v∈betaBack A b m n
    rw [eq]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)))
  have yi (v : Fin (s+1)→K) (hv : v∈U) : βY A v∈U := by
    change βY A v∈betaBack A b m n
    rw [eq]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv))
  have qb : betaSeed A b m 1∈U := by
    change betaSeed A b m 1∈betaBack A b m n
    rw [eq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have cert : βY A b∈U := by
    apply mem_of_invariant_seed Fin.revPerm N NC _ b U
      (fun v hv=>U.smul_mem c (tr v hv)) yi
    have scale : (2:K)*c=((m+2:ℕ):K) := by
      dsimp [c]
      exact (mul_comm _ _).trans (div_mul_cancel₀ _ (by norm_num : (2:K)≠0))
    change (2:K)•(c•mat A.transpose (βY A b)) - βY A (βY A b)∈U
    rw [smul_smul,scale,←weightedSeed_second_exact]
    exact qb
  exact weightedY_b_nonzero ho (by omega)
    (mem_annih.mp (weightedBack_annih ho 0 n (by omega) cert) 1 (one_mem_treeSpace A 0))

theorem weightedBack_rank (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder m r A b) (n : ℕ) (pay : n+2≤r) :
    finrank K (betaBack A b m 0)+n≤finrank K (betaBack A b m n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := ih (by omega)
    have b := Submodule.finrank_lt_finrank_of_lt (weightedBack_strict ha ho n (by omega))
    omega

theorem weighted_lastActive (ho : HasBetaOrder m r A b) (pay : 1≤r) :
    ∃t,LastActive b t := by
  classical
  let U := (Finset.univ : Finset (Fin (s+1))).filter (fun i=>b i≠0)
  have live : U.Nonempty := by
    by_contra no
    have bz : b=0 := by
      ext i
      by_contra hi
      exact no ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have t := ho .leaf (by exact pay)
    rw [bz] at t
    have zz : (0:K)=1/((m+1).factorial:K) := by
      simpa only [betaValue,order,PNat.one_coe,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,
        row_apply,dotProduct,Pi.zero_apply,zero_mul,Finset.sum_const_zero] using t
    exact (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) zz.symm
  let t := U.max' live
  refine ⟨t,⟨(Finset.mem_filter.mp (U.max'_mem live)).2,?_⟩⟩
  intro i hi
  by_contra ni
  exact (not_le_of_gt hi) (U.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni⟩))

omit [CharZero K] in
private lemma weighted_seed_tail (ha : ∀ i j,i≤j→A i j=0) {t : Fin (s+1)}
    (L : LastActive b t) (i : Fin (s+1)) (il : t ≤ i) (k : ℕ) :
    betaSeed A b m k i=-reflectedStageWeight A b (k+1) i := by
  have weight_zero (j : Fin (s+1)) (after : t<j) : reflectedStageWeight A b k j=0 := by
    simp only [reflectedStageWeight,L.after j after,zero_mul]
  have hz := transpose_tail_zero ha weight_zero il
  simp only [betaSeed,Pi.sub_apply,Pi.smul_apply,hz,smul_zero,zero_sub]

omit [CharZero K] in
theorem weighted_last_endpoint (ha : ∀ i j,i≤j→A i j=0) {t : Fin (s+1)}
    (L : LastActive b t) (z : betaSeed A b m 0=0) : reflectedClock A t=0 := by
  have a := congrFun z t
  rw [weighted_seed_tail ha L t le_rfl 0] at a
  have n : b t*reflectedClock A t=0 := by
    simpa only [Pi.zero_apply,neg_eq_zero,reflectedStageWeight,Nat.zero_add,pow_one] using a
  exact (mul_eq_zero.mp n).resolve_left L.live

omit [CharZero K] in
theorem weightedBack_tail (ha : ∀ i j,i≤j→A i j=0) {t : Fin (s+1)}
    (L : LastActive b t) (endpoint : reflectedClock A t=0) (n : ℕ) : betaBack A b m n≤tailZero t := by
  have seed (k : ℕ) : betaSeed A b m k∈tailZero t := by
    apply mem_tailZero.mpr
    intro i ti
    rw [weighted_seed_tail ha L i ti k]
    by_cases eq : i=t
    · subst i
      rw [reflectedStageWeight,endpoint,zero_pow (by omega : k+1≠0),mul_zero,neg_zero]
    · rw [reflectedStageWeight,L.after i (lt_of_le_of_ne ti (Ne.symm eq)),zero_mul,neg_zero]
  induction n with
  | zero => exact (Submodule.span_singleton_le_iff_mem ..).mpr (seed 0)
  | succ n ih =>
    change _⊔_⊔_⊔_ ≤ _
    refine sup_le (sup_le (sup_le ih ?_) ?_) ((Submodule.span_singleton_le_iff_mem ..).mpr (seed 1))
    · rintro _ ⟨v,hv,rfl⟩
      apply mem_tailZero.mpr
      intro i ti
      exact transpose_tail_zero ha (fun _ h=>mem_tailZero.mp (ih hv) _ h.le) ti
    · rintro _ ⟨v,hv,rfl⟩
      apply mem_tailZero.mpr
      intro i ti
      rw [diag_apply,mem_tailZero.mp (ih hv) _ ti,mul_zero]

/-- The whole measured shift-one grade-five/adjoint room. No
hypothesis on positivity, common labels or the first seed is needed. -/
theorem beta_one_eleven_grade_five_room (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) :
    finrank K (treeSpace A 5)+5≤s+1 := by
  have reverse := weightedBack_rank ha ho 4 (by omega)
  have inc := weightedBack_annih ho 5 4 (by omega)
  by_cases z : betaSeed A b 1 0=0
  · obtain ⟨t,L⟩ := weighted_lastActive ho (by omega)
    have endp := weighted_last_endpoint ha L z
    let V := treeSpace A 5 ⊔ K∙coordinate (K:=K) t
    have tOut := beta_one_endpoint_out_five ha ho paid t L.live endp
    have vr : finrank K V=finrank K (treeSpace A 5)+1 :=
      Submodule.finrank_sup_span_singleton tOut
    have am : betaBack A b 1 4≤annih V := by
      change _≤annih (treeSpace A 5 ⊔ K∙coordinate (K:=K) t)
      rw [annih_sup_coordinate]
      intro w hw
      exact mem_zeroAt.mpr ⟨inc hw,mem_tailZero.mp (weightedBack_tail (m:=1) ha L endp 4 hw) _ le_rfl⟩
    have c := Submodule.finrank_mono am
    have exact := finrank_annih V
    rw [Fintype.card_fin] at exact
    omega
  · have d0 : finrank K (betaBack A b 1 0)=1 := finrank_span_singleton z
    have c := Submodule.finrank_mono inc
    have exact := finrank_annih (treeSpace A 5)
    rw [Fintype.card_fin] at exact
    omega

/-- The actual weighted floor reaches sixteen, without the late
chronological detector needed for the final improvement to seventeen. -/
theorem beta_one_eleven_at_least_sixteen (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) : 16≤s+1 := by
  have p := beta_five_forward_rank (0:Fin 2) ha ho (by omega)
  have mid := beta_one_eleven_grade_five_room ha ho paid
  omega

#print axioms weightedBack_rank
#print axioms beta_one_eleven_grade_five_room
#print axioms beta_one_eleven_at_least_sixteen

end
end RKResearch.Certified.Graded.WeightedNative
end
