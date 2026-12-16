module

public import RKCert.ReviewedNative.ACWordComplementaryCut
import RKCert.ReviewedNative.NonsingularACWordStageFloor
import Lean.Elab.Tactic.Omega

public section

/-! # Pair one two-grade increment from each physical word filtration -/

namespace RKResearch.Certified.Graded

open Module Reverse

variable {K : Type*} [Field K] {s h ℓ p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- Set one physical vector to zero and use a constant opposite model.
The split tests already separate both coefficient spaces from their defects. -/
theorem HasACWordOrder.complementary_model_ranks (ho : HasACWordOrder p A b)
    (hp : 2*h+2 ≤ p) :
    finrank K (forwardWordModel A h) = h+1+finrank K (acWordZeroSpace A h) ∧
    finrank K (reverseWordModel A b h) = h+1+finrank K (reverseWordDefect A b h) := by
  let a : Fin (0+1) → K := 1
  have ha : a ≠ 0 := one_ne_zero
  constructor
  · apply finrank_range_sup_eq_of_separation
    intro u hu
    have hx : (0 : Fin s → K) - (∑ k, u k • reflectedClock A ^ k.val) ∈
        acWordZeroSpace A h := by
      rw [zero_sub]
      exact (acWordZeroSpace A h).neg_mem hu
    let w := ∑ j, a j • reflectedStageWeight A b j.val
    have hy : w - (∑ j, a j • reflectedStageWeight A b j.val) ∈ reverseWordDefect A b 0 := by
      rw [show (∑ j, a j • reflectedStageWeight A b j.val) = w from rfl, sub_self]
      exact (reverseWordDefect A b 0).zero_mem
    apply ho.reflected_primitive_separates hx hy le_rfl (Nat.zero_le h) (by omega) ha
    intro n d _ _
    simp only [map_zero]
  · apply finrank_range_sup_eq_of_separation
    intro w hw
    have hy : (0 : Fin s → K) - (∑ j, w j • reflectedStageWeight A b j.val) ∈
        reverseWordDefect A b h := by
      rw [zero_sub]
      exact (reverseWordDefect A b h).neg_mem hw
    let u := ∑ k, a k • reflectedClock A ^ k.val
    have hx : u - (∑ k, a k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A 0 := by
      rw [show (∑ k, a k • reflectedClock A ^ k.val) = u from rfl, sub_self]
      exact (acWordZeroSpace A 0).zero_mem
    by_contra live
    apply ha
    apply ho.reflected_primitive_separates hx hy (Nat.zero_le h) le_rfl (by omega) live
    intro n d _ _
    rw [row_apply, zero_dotProduct]

private theorem reverse_image (ho : HasACWordOrder p A b) (pay : ℓ+1 ≤ p) :
    ∃ R : (Fin s → K) →ₗ[K] (Fin s → K), R.ker ≤ annih (volterra A).range ∧
      (reverseWordModel A b ℓ).map R ≤ reverseWordDefect A b (ℓ+2) := by
  let T := mat A.transpose
  let D := diag (reflectedClock A)
  let R := D.comp T - T.comp D - T.comp T
  let F := reverseWordDefect A b
  let W := reflectedStageWeight A b
  refine ⟨R, ?_, ?_⟩
  · intro w hw
    apply mem_annih.mpr
    rintro _ ⟨v, rfl⟩
    have dual : row (R w) v = row w (volterra A v) := by
      have split (z : Fin s → K) : D z = z - diag (nodes A) z := by
        funext i
        simp [D, reflectedClock, sub_mul]
      simp only [R, T, volterra, LinearMap.sub_apply, LinearMap.comp_apply,
        map_sub, split, row_diag, row_mat_transpose]
      ring
    rw [← dual, LinearMap.mem_ker.mp hw, row_apply, zero_dotProduct]
  have grow {m : ℕ} {v : Fin s → K} (hv : v ∈ F m) :
      T v ∈ F (m+1) ∧ D v ∈ F (m+1) := by
    cases m with
    | zero =>
      have v0 : v = 0 := hv
      simp [v0]
    | succ m =>
      exact ⟨adjointFlag_transpose (monomialCredit A b) m (Submodule.mem_map_of_mem hv),
        adjointFlag_clock (monomialCredit A b) m (Submodule.mem_map_of_mem hv)⟩
  have seed {j m : ℕ} (hj : j ≤ m) : reflectedStageRow A b j ∈ F (m+1) := by
    cases m with
    | zero =>
      rw [show j = 0 by omega]
      exact Submodule.mem_span_singleton_self _
    | succ m => exact adjointFlag_credit (monomialCredit A b) m (monomial_mem_credit m j hj)
  have step (j : ℕ) : ((j+1 : ℕ) : K) • R (W j) =
      D (reflectedStageRow A b j) - T (reflectedStageRow A b j) -
        reflectedStageRow A b (j+1) := by
    have form (k : ℕ) : reflectedStageRow A b k =
        ((k+1 : ℕ) : K) • T (W k) - W (k+1) := rfl
    have advance (k : ℕ) : D (W k) = W (k+1) := by
      ext i
      simp only [D, W, diag_apply, reflectedStageWeight, pow_succ]
      ring
    simp only [R, LinearMap.sub_apply, LinearMap.comp_apply, form, map_sub, map_smul, advance]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  apply Submodule.map_le_iff_le_comap.mpr
  intro v hv
  obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  change R ((∑ j, w j • W j.val) + z) ∈ F (ℓ+2)
  rw [map_add, map_sum]
  apply (F (ℓ+2)).add_mem
  · apply (F (ℓ+2)).sum_mem
    intro j _
    rw [map_smul]
    apply (F (ℓ+2)).smul_mem
    have hj : j.val ≤ ℓ := Nat.le_of_lt_succ j.isLt
    apply ((F (ℓ+2)).smul_mem_iff_of_isUnit
      (ho.hasQuadratureOrder.isUnit (n:=j.val+1) (by omega) (by omega))).mp
    rw [step]
    obtain ⟨t, d⟩ := grow (seed hj)
    exact (F (ℓ+2)).sub_mem ((F (ℓ+2)).sub_mem d t) (seed (Nat.succ_le_succ hj))
  · obtain ⟨t, d⟩ := grow hz
    exact (F (ℓ+2)).sub_mem ((F (ℓ+2)).sub_mem (grow t).2 (grow d).1) (grow t).1

private theorem forward_image (ho : HasACWordOrder p A b) (pay : h+2 ≤ p) :
    (forwardWordModel A h).map (volterra A) ≤ acWordZeroSpace A (h+2) :=
  Submodule.map_le_iff_le_comap.mpr ((forwardWordModel_le A h).trans (volterra_acWordSpace ho h pay))

private theorem forward_two_grade_step_of_local_loss (ho : HasACWordOrder p A b)
    (pay : 2*h+2 ≤ p) :
    finrank K (acWordZeroSpace A h) + h+1 ≤ finrank K (acWordZeroSpace A (h+2)) +
      finrank K (forwardWordModel A h ⊓ (volterra A).ker : Submodule K (Fin s → K)) := by
  have rank := finrank_map_add_localKer (volterra A) (forwardWordModel A h)
  rw [(ho.complementary_model_ranks (h:=h) pay).1] at rank
  have image := Submodule.finrank_mono (forward_image ho (h:=h) (by omega))
  omega

/-- An actual (not a diagonal) Volterra kernel budget pays a solo
forward two-grade increment. No reverse step is charged here. -/
theorem HasACWordOrder.forward_two_grade_step_of_kernel_budget (ho : HasACWordOrder p A b)
    (pay : 2*h+2 ≤ p) {z : ℕ} (kernel : finrank K (volterra A).ker ≤ z) :
    finrank K (acWordZeroSpace A h) + (h+1-z) ≤ finrank K (acWordZeroSpace A (h+2)) := by
  have step := forward_two_grade_step_of_local_loss ho (h:=h) pay
  have loss := Submodule.finrank_mono (inf_le_right :
    forwardWordModel A h ⊓ (volterra A).ker ≤ (volterra A).ker)
  have mono := Submodule.finrank_mono (acWordZeroSpace_mono A (show h ≤ h+2 by omega))
  omega

private theorem reverse_two_grade_step_of_local_loss (ho : HasACWordOrder p A b)
    (pay : 2*ℓ+2 ≤ p) :
    finrank K (reverseWordDefect A b ℓ) + ℓ+1 ≤ finrank K (reverseWordDefect A b (ℓ+2)) +
      finrank K (reverseWordModel A b ℓ ⊓ annih (volterra A).range : Submodule K (Fin s → K)) := by
  obtain ⟨R, ker, image⟩ := reverse_image ho (ℓ:=ℓ) (by omega)
  have rear := finrank_map_add_localKer R (reverseWordModel A b ℓ)
  rw [(ho.complementary_model_ranks (h:=ℓ) pay).2] at rear
  have rear_cap := Submodule.finrank_mono image
  have loss := Submodule.finrank_mono (inf_le_inf (le_refl (reverseWordModel A b ℓ)) ker)
  omega

/-- A solo reverse two-grade increment charges the actual Volterra nullity.
The adjoint loss is the annihilator of the original Volterra image, so
the same global debit as for a solo forward increment is sufficient. -/
theorem HasACWordOrder.reverse_two_grade_debit_of_kernel_budget (ho : HasACWordOrder p A b)
    (pay : 2*ℓ+2 ≤ p) {z : ℕ} (kernel : finrank K (volterra A).ker ≤ z) :
    finrank K (reverseWordDefect A b ℓ) + ℓ+1 ≤ finrank K (reverseWordDefect A b (ℓ+2)) + z := by
  have dim : finrank K (annih (volterra A).range) = finrank K (volterra A).ker := by
    have dual := finrank_annih (volterra A).range
    have rk := (volterra A).finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card] at rk
    omega
  have loss := Submodule.finrank_mono (inf_le_right :
    reverseWordModel A b ℓ ⊓ annih (volterra A).range ≤ annih (volterra A).range)
  exact (reverse_two_grade_step_of_local_loss ho pay).trans
    (Nat.add_le_add_left (loss.trans (dim.le.trans kernel)) _)

private theorem complementary_two_grade_step_of_loss (ho : HasACWordOrder p A b) {z : ℕ}
    (pay : 2 * max h ℓ + 2 ≤ p)
    (joint : finrank K (forwardWordModel A h ⊓ (volterra A).ker : Submodule K (Fin s → K)) +
      finrank K (reverseWordModel A b ℓ ⊓ annih (volterra A).range :
        Submodule K (Fin s → K)) ≤ z) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        z := by
  have front := forward_two_grade_step_of_local_loss ho (h:=h) (by omega)
  have rear := reverse_two_grade_step_of_local_loss ho (ℓ:=ℓ) (by omega)
  omega

/-- Pair two physical two-grade increments. The two losses are charged
against the same set of zero diagonal sites, only once in total. -/
theorem HasACWordOrder.complementary_two_grade_step (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (pay : h+ℓ+max h ℓ+2 ≤ p) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        (zeroDiagonalSites A Finset.univ).card :=
  complementary_two_grade_step_of_loss ho (by omega) (ho.complementary_zero_sites ha pay)

/-- Pair two ordinary two-grade increments with a budget on the
actual local square ranks instead of the number of zero diagonals. -/
theorem HasACWordOrder.complementary_two_grade_step_of_square_budget (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (pay : h+ℓ+max h ℓ+2 ≤ p) {z : ℕ}
    (budget : ∀ t ≤ s, s ≤ z + volterraCutSquareRank A t) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        z :=
  complementary_two_grade_step_of_loss ho (by omega) (ho.complementary_square_budget ha pay budget)

/-- A real explicit last live stage at clock one saves one order on the
paired rank increment when the larger starting grade is reverse. The
smaller positive grade still pays the ordinary model rank separation. -/
theorem HasACWordOrder.complementary_two_grade_step_of_terminal_anchor
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (positive : 1 ≤ h) (less : h < ℓ) (pay : h+2*ℓ+1 ≤ p) {t : Fin s}
    (last : LastActive b t) (diagonal : A t t = 0) (clock : nodes A t = 1) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        (zeroDiagonalSites A Finset.univ).card :=
  complementary_two_grade_step_of_loss ho (by omega)
    (ho.complementary_zero_sites_of_terminal_anchor ha less (by omega) last diagonal clock)

/-- An initial clock-zero block containing the explicit clock-zero
stages pays the critical pair with larger reverse grade, regardless of
the output weights at the endpoints. -/
theorem HasACWordOrder.complementary_two_grade_step_of_initial_clock_zero_block
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (positive : 1 ≤ h) (less : h < ℓ) (pay : h+2*ℓ+1 ≤ p)
    (block : ∀ i : Fin s, A i i = 0 → nodes A i = 0 → ∀ j, j ≤ i → nodes A j = 0) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        (zeroDiagonalSites A Finset.univ).card :=
  complementary_two_grade_step_of_loss ho (by omega)
    (ho.complementary_zero_sites_of_initial_clock_zero_block ha positive less (by omega) block)

/-- The genuine first row with zero entries pays the critical paired
step when the larger starting grade is forward. -/
theorem HasACWordOrder.complementary_two_grade_step_of_zero_first_row [NeZero s]
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (first : ∀ j, A 0 j = 0)
    (positive : 1 ≤ ℓ) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        (zeroDiagonalSites A Finset.univ).card :=
  complementary_two_grade_step_of_loss ho (by omega)
    (ho.complementary_zero_sites_of_zero_first_row ha first less pay)

/-- The literal zero first row and one paid root join pay the
critical step with larger reverse grade. -/
theorem HasACWordOrder.complementary_two_grade_step_of_reverse_zero_first_row_fork [NeZero s]
    (ho : HasACWordOrder p A b) {q : ℕ} (fork : HasACWordForkOrder q A b)
    (ha : A.IsLowerTriangular) (first : ∀ j, A 0 j = 0)
    (positive : 1 ≤ h) (less : h < ℓ) (pay : h+2*ℓ+1 ≤ p) (forkPay : 2*h+ℓ+1 ≤ q) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        (zeroDiagonalSites A Finset.univ).card :=
  complementary_two_grade_step_of_loss ho (by omega)
    (ho.complementary_zero_sites_of_reverse_zero_first_row_fork fork ha first positive less
      (by omega) (by omega))

/-- A cap on distinct off-endpoint suffix clocks pays a forward-larger pair. -/
theorem HasACWordOrder.complementary_two_grade_step_of_forward_endpoint_tail
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (positive : 1 ≤ ℓ) (less : ℓ < h) (pay : 2*h+ℓ+1 ≤ p)
    (count : ForwardEndpointTailCap A h) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        (zeroDiagonalSites A Finset.univ).card :=
  complementary_two_grade_step_of_loss ho (by omega)
    (ho.complementary_zero_sites_of_forward_endpoint_tail ha positive less pay count)

/-- A cap on distinct off-endpoint prefix clocks pays a reverse-larger pair. -/
theorem HasACWordOrder.complementary_two_grade_step_of_reverse_endpoint_tail
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (positive : 1 ≤ h) (less : h < ℓ) (pay : h+2*ℓ+1 ≤ p)
    (count : ReverseEndpointTailCap A ℓ) :
    finrank K (acWordZeroSpace A h) + finrank K (reverseWordDefect A b ℓ) + h+ℓ+2 ≤
      finrank K (acWordZeroSpace A (h+2)) + finrank K (reverseWordDefect A b (ℓ+2)) +
        (zeroDiagonalSites A Finset.univ).card :=
  complementary_two_grade_step_of_loss ho (by omega)
    (ho.complementary_zero_sites_of_reverse_endpoint_tail ha positive less (by omega) count)

end RKResearch.Certified.Graded
