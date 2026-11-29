module

public import RKCert.ReviewedNative.ERKGradeFiveSurplus
public import RKCert.ReviewedNative.TerminalCapacity
public import RKCert.ReviewedNative.ReverseInvariantBudget
public import RKCert.ReviewedNative.NativeClockStaircase

@[expose] public section

/-! # Paid physical equality at order ten and width fourteen

This is an ingress on the repository's reviewed rooted-tree order; it
keeps every physical row and allows zero output weights and repeated
clocks. The real impossibility of this width is not asserted here.
-/

namespace RKResearch.Certified.Graded.ERK10
open RKResearch Module Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The ordinary fourteen-stage floor, with no assumptions on support or
sign. The forward rank is paid at the even midpoint, not at order eleven. -/
theorem order_ten_at_least_fourteen
    (ha : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 10 A b) : 14 ≤ s := by
  have five := grade_five_surplus_of_reviewed_order ha ho (by decide)
  have back := backward_count ha ho 5 3 (by decide)
  cases s with
  | zero =>
    obtain ⟨i, _⟩ := exists_lastActive ho (by decide)
    exact Fin.elim0 i
  | succ s =>
    have mid := explicit_midpoint_rank_eq ha ho (q := 5) (by decide) (by decide)
    change finrank K (treeSpace A 5) = 6 + finrank K (zeroSpace A 5) at mid
    omega

variable {T : Matrix (Fin 14) (Fin 14) K} {w : Fin 14 → K}

/-- The native grades and true physical endpoint at the even equality
width. The reverse rows here are elements of the actual coordinate dual,
not elementary weights of a hypothetical weighted-transposed method. -/
structure EqualityFrame (T : Matrix (Fin 14) (Fin 14) K) (w : Fin 14 → K) : Prop where
  f5 : finrank K (zeroSpace T 5) = 5
  e5 : finrank K (treeSpace T 5) = 11
  firstZero : firstSeed T w = 0
  terminal : LastActive w (Fin.last 13)
  terminalClock : nodes T (Fin.last 13) = 1
  terminalColumn : coordinate (K := K) (Fin.last 13) ∈ treeSpace T 5
  forward : ∀ j, 5 ≤ j → j ≤ 8 → finrank K (treeSpace T j) = j+6
  reverse : ∀ n, n ≤ 3 → finrank K (back T w n) = n ∧
    back T w n = primitiveBack T w n ∧ back T w n = annih (treeSpace T (8-n))

omit [CharZero K] in
/-- An actual forward numerical plateau between grades five and eight
would put a nonzero jointly invariant plane in the whole paid reverse
capacity. The proof uses the original transpose and reflected clock. -/
private theorem treeSpace_growth (ha : ∀ i j, i ≤ j → T i j = 0)
    (ho : HasOrder 10 T w) (e5 : finrank K (treeSpace T 5) = 11)
    {j : ℕ} (lo : 5 ≤ j) (hi : j < 8) :
    treeSpace T j < treeSpace T (j+1) := by
  refine lt_of_le_of_ne (treeSpace_mono T (Nat.le_succ _)) ?_
  intro plateau
  let U := annih (treeSpace T j)
  have invA : ∀ v ∈ U, mat T.transpose v ∈ U := by
    intro v hv
    have inc := mat_treeSpace T j
    rw [←plateau] at inc
    exact annih_map_transpose inc (Submodule.mem_map_of_mem hv)
  have invY : ∀ v ∈ U, diag (reflectedClock T) v ∈ U := by
    intro v hv
    have inc := reflectedClock_treeSpace T j
    rw [←plateau] at inc
    exact annih_map_diag inc (Submodule.mem_map_of_mem hv)
  have z := no_joint_invariant_of_paid_capacity ha ho (j := 5) (n := 3) (by decide)
    (by omega) U (annih_antitone (treeSpace_mono T lo)) invA invY
  have cnt := finrank_annih (treeSpace T j)
  change finrank K (treeSpace T j) + finrank K U = Fintype.card (Fin 14) at cnt
  rw [z,finrank_bot,Fintype.card_fin] at cnt
  have cap := backward_count ha ho j (8-j) (by omega)
  omega

/-- Produce all midpoint flags and the original live terminal directly
from reviewed HasOrder 10, with no separate order hypotheses. -/
theorem equality_frame (ha : ∀ i j, i ≤ j → T i j = 0) (ho : HasOrder 10 T w) :
    EqualityFrame T w := by
  have five := grade_five_surplus_of_reviewed_order ha ho (by decide)
  have mid := explicit_midpoint_rank_eq ha ho (q := 5) (by decide) (by decide)
  change finrank K (treeSpace T 5) = 6 + finrank K (zeroSpace T 5) at mid
  have bound := backward_count ha ho 5 3 (by decide)
  have e5 : finrank K (treeSpace T 5) = 11 := by omega
  have f5 : finrank K (zeroSpace T 5) = 5 := by omega
  have last : LastActive w (Fin.last 13) := by
    refine ⟨?_, fun i hi => (not_lt_of_ge (Fin.le_last i) hi).elim⟩
    intro dead
    have zero (i : Fin 14) (hi : 13 ≤ i.val) : w i = 0 := by
      have same : i = Fin.last 13 := Fin.ext (by
        change i.val=13
        have := i.isLt
        omega)
      simpa only [same] using dead
    let len : 13 ≤ 14 := by decide
    have small := order_ten_at_least_fourteen
      (prefix_strict_lower ha len) (prefix_hasOrder_of_suffix_zero ha ho len zero)
    omega
  obtain ⟨seed, clock, _, col⟩ := reverse_capacity_terminal ha ho
    (j := 5) (n := 3) (by decide) (by omega) last
  have step (j : ℕ) (lo : 5 ≤ j) (hi : j < 8) :
      finrank K (treeSpace T j) < finrank K (treeSpace T (j+1)) :=
    Submodule.finrank_lt_finrank_of_lt (treeSpace_growth ha ho e5 lo hi)
  have e6 := step 5 (by decide) (by decide)
  have e7 := step 6 (by decide) (by decide)
  have e8 := step 7 (by decide) (by decide)
  change finrank K (treeSpace T 5) < finrank K (treeSpace T 6) at e6
  change finrank K (treeSpace T 6) < finrank K (treeSpace T 7) at e7
  change finrank K (treeSpace T 7) < finrank K (treeSpace T 8) at e8
  have forward (j : ℕ) (lo : 5 ≤ j) (hi : j ≤ 8) :
      finrank K (treeSpace T j) = j+6 := by
    have upper := backward_count ha ho j (8-j) (by omega)
    have c : j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
    rcases c with rfl | rfl | rfl | rfl <;> omega
  refine ⟨f5, e5, seed, last, clock, col _ le_rfl, forward, ?_⟩
  intro n hn
  have cap : finrank K (annih (treeSpace T (8-n))) = n := by
    have e := finrank_annih (treeSpace T (8-n))
    rw [Fintype.card_fin, forward _ (by omega) (by omega)] at e
    omega
  have backInc := back_annih ho (8-n) n (by omega)
  have primInc := primitiveBack_annih ho (8-n) n (by omega)
  have gain := back_finrank ha ho n (by omega)
  rw [first_dim_zero seed, zero_add] at gain
  have rank := Submodule.finrank_mono backInc
  have be : back T w n = annih (treeSpace T (8-n)) :=
    Submodule.eq_of_le_of_finrank_le backInc (by omega)
  have pe : primitiveBack T w n = annih (treeSpace T (8-n)) := by
    apply le_antisymm primInc
    rw [← be]
    exact back_le_primitiveBack n
  exact ⟨by omega, be.trans pe.symm, be⟩

omit [CharZero K] in
/-- The original matrix and the physical reflected weight solve the
whole first adjoint condition, including at zero weights. -/
theorem EqualityFrame.adjoint_one (S : EqualityFrame T w) :
    mat T.transpose w = reflectedStageWeight T w 1 := by
  have h := S.firstZero
  have bw : reflectedStageWeight T w 0 = w := by ext i; simp [reflectedStageWeight]
  change reflectedStageRow T w 0 = 0 at h
  rw [reflectedStageRow, bw, Nat.zero_add, Nat.cast_one, one_smul, sub_eq_zero] at h
  exact h

omit [CharZero K] in
/-- Physical fourth-grade cleanliness of the final stage, using a
genuine paid product of grades four and five. -/
theorem EqualityFrame.terminal_pure_zero (ho : HasOrder 10 T w) (S : EqualityFrame T w)
    {v : Fin 14 → K} (hv : v ∈ zeroSpace T 4) : v (Fin.last 13) = 0 := by
  have z := probe_zeroSpace (k:=0) ho (by decide : 0+(4+5)+1≤10)
    (zeroSpace_mul_treeSpace ho (by decide : 5+1≤10) hv S.terminalColumn)
  change row (fun i => w i * (nodes T i)^0) (diag v (coordinate (Fin.last 13))) = 0 at z
  rw [←row_diag, row_coordinate, diag_apply] at z
  simp only [pow_zero,mul_one] at z
  exact (mul_eq_zero.mp z).resolve_right S.terminal.live

omit [CharZero K] in
/-- Literal size-nine rooted columns already span the entire original
coordinate space. This equality is not a statement about pulled-back
profiles of a shortened tableau. -/
theorem EqualityFrame.e8_top (S : EqualityFrame T w) : treeSpace T 8 = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [S.forward 8 (by decide) (by decide), finrank_top, Module.finrank_fin_fun]

omit [CharZero K] in
/-- Distinct original physical stages cannot have identical incoming
rows: otherwise not even the complete numerical tree room separates them. -/
theorem EqualityFrame.rows_distinct (S : EqualityFrame T w)
    {i j : Fin 14} (ne : i ≠ j) : ¬ ∀ k, T i k = T j k := by
  intro same
  let L : (Fin 14 → K) →ₗ[K] K :=
    LinearMap.proj (R:=K) (φ:=fun _ : Fin 14 => K) i -
      LinearMap.proj (R:=K) (φ:=fun _ : Fin 14 => K) j
  have eq : treeSpace T 8 ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    change Φ t T i - Φ t T j = 0
    clear ht
    induction t with
    | leaf => simp [Φ]
    | butcherProduct u v hu _ =>
      simp only [Φ, Pi.mul_apply, Matrix.mulVec, dotProduct, same, sub_eq_zero.mp hu,
        sub_self]
  have all : (⊤ : Submodule K (Fin 14 → K)) ≤ L.ker := S.e8_top ▸ eq
  have bad := all (Submodule.mem_top (x := coordinate (K:=K) i))
  change coordinate (K:=K) i i - coordinate (K:=K) i j = 0 at bad
  simp [coordinate, Ne.symm ne] at bad

omit [CharZero K] in
/-- If the second physical clock were zero, the first two physical rows
of the strict matrix would be identical. -/
theorem EqualityFrame.second_clock_ne_zero (ha : ∀ i j, i ≤ j → T i j = 0)
    (S : EqualityFrame T w) : nodes T (1 : Fin 14) ≠ 0 := by
  intro hz
  have pred (j : Fin 14) (hj : j ≠ 0) : (1 : Fin 14) ≤ j := by
    by_contra! ll
    exact hj ((Fin.lt_one_iff j).mp ll)
  have row0 (j : Fin 14) : T 0 j = 0 := ha _ _ (Fin.zero_le j)
  have row1 (j : Fin 14) : T 1 j = 0 := by
    by_cases h : j=0
    · subst j
      simpa only [nodes, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
        Fin.sum_univ_succ, ha _ _ (pred _ (Fin.succ_ne_zero _)),
        Finset.sum_const_zero, add_zero] using hz
    · exact ha _ _ (pred _ h)
  exact S.rows_distinct (i:=0) (j:=1) (by decide) (fun k => (row0 k).trans (row1 k).symm)

/-- The actual physical quadratic defect at stage two is nonzero. -/
theorem EqualityFrame.second_defect_ne_zero (ha : ∀ i j, i ≤ j → T i j = 0)
    (S : EqualityFrame T w) : OneOff.g T (1 : Fin 14) ≠ 0 := by
  have pre (i : Fin 14) (hi : i < (1 : Fin 14)) : nodes T i = 0 := by
    rw [(Fin.lt_one_iff i).mp hi]
    simp [nodes, Matrix.mulVec, dotProduct, fun j => ha 0 j (Fin.zero_le j)]
  have z : mat T (nodes T) (1 : Fin 14) = 0 := causal_mat ha (1 : Fin 14) _ pre
  rw [OneOff.g_apply, z, zero_sub]
  exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ (S.second_clock_ne_zero ha)) (by norm_num))

/-- Numerical entrance to the cubic/quartic dispatch. The known written
exclusions of cubic rank three are deliberately not assumed. -/
theorem EqualityFrame.low_rank_window (ha : ∀ i j, i ≤ j → T i j = 0)
    (ho : HasOrder 10 T w) (S : EqualityFrame T w) :
    2 ≤ finrank K (zeroSpace T 3) ∧
    finrank K (zeroSpace T 3) < finrank K (zeroSpace T 4) ∧
    finrank K (zeroSpace T 4) ≤ 4 := by
  have sep := explicit_coeff_separated ha ho (q := 5) (by decide)
  have lo := zeroSpace_finrank ha ho (n := 2) (by decide)
  have s34 := Submodule.finrank_lt_finrank_of_lt
    (zeroSpace_strict_of_separation ha (j:=3) sep (by decide) (by decide))
  have s45 := Submodule.finrank_lt_finrank_of_lt
    (zeroSpace_strict_of_separation ha (j:=4) sep (by decide) (by decide))
  change finrank K (zeroSpace T 4) < finrank K (zeroSpace T 5) at s45
  exact ⟨lo, s34, by have := S.f5; omega⟩

/-- In the rank-three quartic branch, the true cubic space necessarily
advances by one ordinary clock mark. Any mask annihilating the whole cubic
space and commuting with clock multiplication also annihilates the quartic. -/
theorem EqualityFrame.rank_three_quartic (ha : ∀ i j, i ≤ j → T i j = 0)
    (ho : HasOrder 10 T w) (S : EqualityFrame T w) (f4 : finrank K (zeroSpace T 4) = 3) :
    finrank K (zeroSpace T 3) = 2 ∧
    zeroSpace T 4 = zeroSpace T 3 ⊔ (zeroSpace T 3).map (diag (nodes T)) := by
  obtain ⟨a, b, _⟩ := S.low_rank_window ha ho
  have f3 : finrank K (zeroSpace T 3) = 2 := by omega
  have sep : PolySeparated T 3 := PolySeparated.of_coeff
    (explicit_coeff_separated ha ho (q:=3) (by decide))
  have esc : ¬ (zeroSpace T 3).map (diag (nodes T)) ≤ zeroSpace T 3 := by
    intro inv
    have cost := clock_invariant_outgoing ha sep le_rfl inv
    rw [f3, f4] at cost
    omega
  exact ⟨f3, zeroSpace_clock_step_of_unit (by change finrank K (zeroSpace T 4) ≤ _; omega) esc⟩

end
end RKResearch.Certified.Graded.ERK10
