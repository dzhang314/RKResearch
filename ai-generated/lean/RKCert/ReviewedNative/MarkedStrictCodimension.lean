module

public import RKCert.ReviewedNative.GradedPrimitives
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.ReverseFlag
public import RKCert.ReviewedNative.WeightedClockBand
public import RKCert.ReviewedNative.DIRKSeedReduction

@[expose] public section

/-! A strict codimension for a genuine marked defect on sufficiently many
distinct active abscissae. Here the repository's treeSpace A j contains trees
of size at most j+1. No clocks or weights are pooled before applying the
weighted-site rank lemma. -/
namespace RKResearch.Certified.Graded.Reverse.MarkedStrict

open RKResearch Polynomial Module RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Classical Matrix

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem small_natdeg {P : K[X]} {k : ℕ}
    (h : P.degree < ((k+1 : ℕ) : WithBot ℕ)) : P.natDegree ≤ k := by
  by_cases z : P = 0
  · simp [z]
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt z).mpr h)

/-- Even a priori vanishing of all other adjoints cannot make both of the
native reflected rows numbered 1 and 2 vanish. -/
theorem exists_nonzero_annih (ha : A.IsLowerTriangular) (ho : HasOrder p A b)
    {j : ℕ} (pay : j+4 ≤ p) :
    ∃ w ∈ annih (treeSpace A j), w ≠ 0 := by
  by_contra! h
  have h₁ := h _ (reflectedStageRow_annih ho j 1 (by omega))
  have h₂ := h _ (reflectedStageRow_annih ho j 2 (by omega))
  let B : Submodule K (Fin s → K) := ⊥
  have zN : ∀ x ∈ B, mat A.transpose x ∈ B := by
    intro x hx
    obtain rfl : x = 0 := hx
    simpa only [map_zero] using B.zero_mem
  have zY : ∀ x ∈ B, diag (reflectedClock A) x ∈ B := by
    intro x hx
    obtain rfl : x = 0 := hx
    simpa only [map_zero] using B.zero_mem
  have e₁ : reflectedStageRow A b 1 ∈ B := by rw [h₁]; exact B.zero_mem
  have e₂ : reflectedStageRow A b 2 ∈ B := by rw [h₂]; exact B.zero_mem
  have z := reverse_dirk_seeds_force_clock ha B zN zY e₁ e₂
  have dead : diag (reflectedClock A) b = 0 := z
  apply reflected_target_ne_zero ho (by omega)
  simp [dead]

/-- A degree-g native defect against every actual grade-j stage, with a
degree-k marking polynomial, fits the single original-tree order budget. -/
theorem band_le_annih (ho : HasOrder p A b) {f : Fin s → K} {g j k : ℕ}
    (hf : f ∈ zeroSpace A g) (pay : g+j+k+1 ≤ p) :
    weightedBand (nodes A) (diag b f) (k+1) ≤ annih (treeSpace A j) := by
  intro z hz
  obtain ⟨P,dP,rfl⟩ := mem_weightedBand.mp hz
  have ep := evalNodes_mem_treeSpace A P (small_natdeg dP)
  apply mem_annih.mpr
  intro v hv
  have mul := zeroSpace_mul_treeSpace ho (by omega : k+j+1≤p) hf
    (treeSpace_mul ep hv)
  have zero := LinearMap.mem_ker.mp
    ((probe_zeroSpace (j := g+(k+j)) (k := 0) ho (by omega)) mul)
  have flip : weightedEval (nodes A) (diag b f) P =
      diag (evalNodes A P) (diag f b) := by
    ext i
    simp only [weightedEval_apply,evalNodes_apply,diag_apply]
    ac_rfl
  rw [flip,row_diag,row_diag]
  change row b (f * (evalNodes A P * v)) = 0
  simpa only [probe,pow_zero,mul_one] using zero

/-- A nonzero row cannot keep all k+2 successive clock multiples in a
degree-k weighted band on k+2 scalar sites. This direct version needs
no reverse flag, endpoint assumptions, or tableau imports of its own. -/
private theorem no_long_weighted_shift {c d v : Fin s → K} {k : ℕ}
    (big : k+1 < (weightedSites c d).card)
    (paid : ∀ a ≤ k+1, ∃ P : K[X], P.natDegree ≤ k ∧
      weightedEval c d P = fun i => c i ^ a * v i) : v = 0 := by
  classical
  choose get dg eq using paid
  let Q (a : ℕ) := if ha : a ≤ k+1 then get a ha else 0
  have dq (a) (ha : a ≤ k+1) : (Q a).natDegree ≤ k := by
    simpa only [Q,dite_eq_left ha] using dg a ha
  have ev (a) (ha : a ≤ k+1) :
      weightedEval c d (Q a) = fun i => c i ^ a * v i := by
    simpa only [Q,dite_eq_left ha] using eq a ha
  have degBelow {P : K[X]} (h : P.natDegree ≤ k+1) :
      P.degree < ((weightedSites c d).card : WithBot ℕ) := by
    exact degree_le_natDegree.trans_lt (by exact_mod_cast h.trans_lt big)
  have next (a) (ha : a+1 ≤ k+1) : Q (a+1) = X * Q a := by
    apply eq_of_degrees_lt_of_eval_finset_eq (weightedSites c d)
    · exact degBelow ((dq _ ha).trans (by omega))
    · apply degBelow
      have z := natDegree_mul_le (p := (X : K[X])) (q := Q a)
      rw [natDegree_X] at z
      have := dq a (by omega)
      omega
    · intro x hx
      obtain ⟨i,hd,rfl⟩ := mem_weightedSites.mp hx
      apply mul_right_cancel₀ hd
      have e₀ := congrFun (ev a (by omega)) i
      have e₁ := congrFun (ev (a+1) ha) i
      simp only [weightedEval_apply] at e₁ e₀
      rw [pow_succ',mul_assoc,← e₀] at e₁
      simpa only [eval_mul,eval_X,mul_assoc] using e₁
  have pw (a) (ha : a ≤ k+1) : Q a = X^a * Q 0 := by
    induction a with
    | zero => simp
    | succ a ih => rw [next a ha,ih (by omega),pow_succ',mul_assoc]
  have zero : Q 0 = 0 := by
    by_contra nz
    have z := dq (k+1) le_rfl
    rw [pw _ le_rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) nz,natDegree_pow,natDegree_X,mul_one] at z
    omega
  have e := ev 0 (by omega)
  simpa only [zero,map_zero,pow_zero,one_mul] using e.symm

private theorem shifts_in_annih {j k : ℕ} {w : Fin s → K}
    (hw : w ∈ annih (treeSpace A (j+k+1))) {a : ℕ} (paid : a ≤ k+1) :
    (fun i => nodes A i ^ a * w i) ∈ annih (treeSpace A j) := by
  apply mem_annih.mpr
  intro v hv
  have ce : (fun i => nodes A i ^ a) ∈ treeSpace A a := by
    have e := evalNodes_mem_treeSpace A ((X : K[X]) ^ a) (q := a) (by simp)
    have eq : evalNodes A ((X : K[X]) ^ a) = (fun i => nodes A i ^ a) := by
      ext i
      simp only [evalNodes_apply,eval_pow,eval_X]
    rwa [eq] at e
  have m := treeSpace_mul ce hv
  have h := mem_annih.mp hw _ (treeSpace_mono A (by omega : a+j≤j+k+1) m)
  rw [row_apply] at h ⊢
  convert h using 1
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ac_rfl

/-- d=size of the discrepancy is g+1. The affordable base tree size is
j+1. At p=14, g=4, j=7, k=2 this says the through-size-eight stage
span has codimension at least four. -/
theorem marked_strict_codimension (ha : A.IsLowerTriangular) (ho : HasOrder p A b)
    {f : Fin s → K} {g j k : ℕ} (hf : f ∈ zeroSpace A g) (hg : 4≤g)
    (pay : g+j+k+1 ≤ p)
    (sites : k+2 ≤ (weightedSites (nodes A) (diag b f)).card) :
    k+2 ≤ finrank K (annih (treeSpace A j)) := by
  classical
  let W := weightedBand (nodes A) (diag b f) (k+1)
  have inside : W ≤ annih (treeSpace A j) := band_le_annih ho hf pay
  have wr : finrank K W = k+1 := weightedBand_rank _ _ _ (by omega)
  by_contra! cap
  have eq : W = annih (treeSpace A j) :=
    Submodule.eq_of_le_of_finrank_le inside (by omega)
  obtain ⟨w,hw,hn⟩ := exists_nonzero_annih ha ho (j:=j+k+1) (by omega)
  have trace (a : ℕ) (pa : a≤k+1) :
      ∃ P : K[X], P.natDegree≤k ∧ weightedEval (nodes A) (diag b f) P =
        (fun i => nodes A i ^ a * w i) := by
    have h : (fun i => nodes A i ^ a * w i) ∈ W := by
      rw [eq]
      exact shifts_in_annih hw pa
    obtain ⟨P,dP,ep⟩ := mem_weightedBand.mp h
    exact ⟨P,small_natdeg dP,ep⟩
  exact hn (no_long_weighted_shift (by omega :
    k+1 < (weightedSites (nodes A) (diag b f)).card) trace)

/-- Concrete p=14 instance in ordinary rank, without any cardinality
assumption on the whole list of physical stages. -/
theorem dirk14_size_eight_rank (ha : A.IsLowerTriangular) (ho : HasOrder 14 A b)
    {f : Fin s → K} (hf : f ∈ zeroSpace A 4)
    (sites : 4 ≤ (weightedSites (nodes A) (diag b f)).card) :
    finrank K (treeSpace A 7)+4 ≤ s := by
  have h := marked_strict_codimension ha ho (g:=4) (j:=7) (k:=2) hf
    (by decide) (by decide) sites
  have dim := finrank_annih (treeSpace A 7)
  rw [Fintype.card_fin] at dim
  omega

end
end RKResearch.Certified.Graded.Reverse.MarkedStrict
