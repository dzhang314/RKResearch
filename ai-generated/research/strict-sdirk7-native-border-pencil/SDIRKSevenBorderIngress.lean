module
public import RKCert.Research.SDIRKSevenEightStageSigns
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch FiniteRootedTree Module Reverse
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K}

/-- An ordinary order-seven paid annihilator, using the actual graded-
 two tree space, not an assumed moment matrix. -/
def paidSpace (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) :
    Submodule K (Fin 8 → K) := (annih (treeSpace A 2)).comap (diag b)

theorem paidSpace_rank_le (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i, A i i ≠ 0) (hb : ∀ i, b i ≠ 0) : finrank K (paidSpace A b) ≤ 4 := by
  have hi : Function.Injective (diag b) := by
    intro x y h
    funext i
    exact mul_left_cancel₀ (hb i) (congrFun h i)
  have hr := congrArg (fun xs : List ℕ => xs[2]!) (grade_ranks ho ha hn)
  change finrank K (treeSpace A 2) = 4 at hr
  have ea := finrank_annih (treeSpace A 2)
  rw [hr, Fintype.card_fin] at ea
  have hle : (paidSpace A b).map (diag b) ≤ annih (treeSpace A 2) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have rle := Submodule.finrank_mono hle
  have e := finrank_map_add_inf_ker (paidSpace A b) (diag b)
  rw [LinearMap.ker_eq_bot.mpr hi, inf_bot_eq, finrank_bot, add_zero] at e
  omega

/-- Quadratic defects and their paid multiplications can enter the same
 rank-four annihilator. -/
theorem mem_paidSpace_of_defect (ho : HasOrder 7 A b) {v : Fin 8 → K}
    (hv : v ∈ zeroSpace A 4) : v ∈ paidSpace A b :=
  mem_annih.mpr (fun _ w => paid_pair_zero ho (by decide : 4+2+1≤7) hv w)

/-- The scaled abscissa labels are literally the row sums of `z • A`. -/
abbrev clock (z : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K := nodes (z • A)

/-- The scaled seed is literally `2 B (B 1) - (B 1)^2`, for `B=z • A`. -/
abbrev seed (z : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K := SDIRKSix.seed (z • A)

lemma clock_scale (z : K) (A : Matrix (Fin 8) (Fin 8) K) : clock z A = z • nodes A :=
  Matrix.smul_mulVec z A 1

lemma seed_scale (z : K) (A : Matrix (Fin 8) (Fin 8) K) : seed z A = z^2 • SDIRKSix.seed A := by
  simp only [seed, SDIRKSix.seed, show nodes (z • A) = z • nodes A from clock_scale z A,
    mat_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diag_apply]
  ring

def clockSeed (z : K) (A : Matrix (Fin 8) (Fin 8) K) (j : ℕ) : Fin 8 → K :=
  fun i => (clock z A i)^j * seed z A i

private lemma clockSeed_defect (A : Matrix (Fin 8) (Fin 8) K) (j : ℕ) :
    (fun i => (nodes A i)^j * SDIRKSix.seed A i) ∈ zeroSpace A (2+j) := by
  induction j with
  | zero => simpa using SDIRKSix.seed_zero A
  | succ j hj =>
    have e := diag_zeroSpace A (2+j) hj
    change diag (nodes A) (fun i => (nodes A i)^j * SDIRKSix.seed A i) ∈
      zeroSpace A ((2+j)+1) at e
    have h : (fun i => (nodes A i)^(j+1)*SDIRKSix.seed A i) =
        diag (nodes A) (fun i => (nodes A i)^j * SDIRKSix.seed A i) := by
      funext i
      simp only [diag_apply, pow_succ]
      ring
    rw [h]
    exact e

theorem clockSeed_mem (ho : HasOrder 7 A b) (z : K) (j : Fin 3) :
    clockSeed z A j.val ∈ paidSpace A b := by
  have eq : clockSeed z A j.val = z^(j.val+2) •
      (fun i => (nodes A i)^j.val * SDIRKSix.seed A i) := by
    funext i
    simp only [clockSeed, clock_scale, seed_scale, Pi.smul_apply, smul_eq_mul, pow_add, mul_pow]
    ring
  rw [eq]
  exact (paidSpace A b).smul_mem _ (mem_paidSpace_of_defect ho
    (zeroSpace_mono A (by have := j.isLt; omega) (clockSeed_defect A j.val)))

def seedSquare (z : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K := seed z A * seed z A

theorem seedSquare_mem (ho : HasOrder 7 A b) (z : K) : seedSquare z A ∈ paidSpace A b := by
  have eq : seedSquare z A = z^4 • (SDIRKSix.seed A * SDIRKSix.seed A) := by
    funext i
    simp only [seedSquare, seed_scale, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq]
  exact (paidSpace A b).smul_mem _ (mem_paidSpace_of_defect ho
    (zeroSpace_mul (SDIRKSix.seed_zero A) (SDIRKSix.seed_zero A)))

/-- Shifted Legendre columns at the literal clock of the normalized tableau. -/
def leg3 (z : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K :=
  fun i => 20*(clock z A i)^3 - 30*z*(clock z A i)^2 + 12*z^2*clock z A i - z^3

def leg4 (z : K) (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K :=
  fun i => 70*(clock z A i)^4 - 140*z*(clock z A i)^3 + 90*z^2*(clock z A i)^2 -
    20*z^3*clock z A i + z^4

private def clockPower (A : Matrix (Fin 8) (Fin 8) K) (j : ℕ) : Fin 8 → K :=
  fun i => (nodes A i)^j

private lemma clock_row (j : ℕ) (w : Fin 8 → K) :
    row (diag b (clockPower A j)) w = probe A b j w := rfl

private def pure3 (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K :=
  (20:K) • clockPower A 3 - (30:K) • clockPower A 2 + (12:K) • clockPower A 1 - clockPower A 0

private def pure4 (A : Matrix (Fin 8) (Fin 8) K) : Fin 8 → K :=
  (70:K) • clockPower A 4 - (140:K) • clockPower A 3 + (90:K) • clockPower A 2 -
    (20:K) • clockPower A 1 + clockPower A 0

private lemma leg3_pure (z : K) : leg3 z A = z^3 • pure3 A := by
  funext i
  simp only [leg3, pure3, clockPower, clock_scale, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Pi.add_apply, pow_zero, pow_one]
  ring

private lemma leg4_pure (z : K) : leg4 z A = z^4 • pure4 A := by
  funext i
  simp only [leg4, pure4, clockPower, clock_scale, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Pi.add_apply, pow_zero, pow_one]
  ring

private lemma row_pure3 (w : Fin 8 → K) : row (diag b (pure3 A)) w =
    20*probe A b 3 w-30*probe A b 2 w+12*probe A b 1 w-probe A b 0 w := by
  simp only [pure3, map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, clock_row]

private lemma row_pure4 (w : Fin 8 → K) : row (diag b (pure4 A)) w =
    70*probe A b 4 w-140*probe A b 3 w+90*probe A b 2 w-20*probe A b 1 w+probe A b 0 w := by
  simp only [pure4, map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, clock_row]

private lemma normProbe_value (ho : HasOrder 7 A b) (t : FiniteRootedTree) (j : ℕ)
    (budget : j+(t.order:ℕ) ≤ 7) :
    probe A b j (normTree A t) = ((j+(t.order:ℕ):ℕ):K)⁻¹ := by
  have h := probe_normTree ho t j budget
  have hn : ((j+(t.order:ℕ):ℕ):K) ≠ 0 :=
    (ho.natCast_isUnit (by have := t.order.pos; omega) budget).ne_zero
  calc
    _ = ((j+(t.order:ℕ):ℕ):K)⁻¹ * (((j+(t.order:ℕ):ℕ):K) * probe A b j (normTree A t)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = _ := by rw [h,mul_one]

private lemma paid_of_norm_rows (ho : HasOrder 7 A b) (x : Fin 8 → K)
    (h : ∀ t : FiniteRootedTree, (t.order:ℕ) ≤ 3 → row (diag b x) (normTree A t) = 0) :
    x ∈ paidSpace A b := by
  apply mem_annih.mpr
  have incl : treeSpace A 2 ≤ (row (diag b x)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hh : (((t.forestFactorial:ℕ):K) * row (diag b x) (Φ t A)) = 0 := by
      simpa only [normTree, map_smul, smul_eq_mul] using h t ht
    exact (mul_eq_zero.mp hh).resolve_left (forestFactorial_isUnit ho t (by omega)).ne_zero
  exact fun v hv => LinearMap.mem_ker.mp (incl hv)

variable [CharZero K]

theorem leg3_mem (ho : HasOrder 7 A b) (z : K) : leg3 z A ∈ paidSpace A b := by
  rw [leg3_pure]
  apply (paidSpace A b).smul_mem
  apply paid_of_norm_rows ho
  intro t ht
  rw [row_pure3]
  have hr (j : ℕ) (hj : j≤3) := normProbe_value ho t j (by omega)
  rw [hr 3 (by decide), hr 2 (by decide), hr 1 (by decide), hr 0 (by decide)]
  have h : (t.order:ℕ)=1 ∨ (t.order:ℕ)=2 ∨ (t.order:ℕ)=3 := by have := t.order.pos; omega
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem leg4_mem (ho : HasOrder 7 A b) (z : K) : leg4 z A ∈ paidSpace A b := by
  rw [leg4_pure]
  apply (paidSpace A b).smul_mem
  apply paid_of_norm_rows ho
  intro t ht
  rw [row_pure4]
  have hr (j : ℕ) (hj : j≤4) := normProbe_value ho t j (by omega)
  rw [hr 4 (by decide), hr 3 (by decide), hr 2 (by decide), hr 1 (by decide), hr 0 (by decide)]
  have h : (t.order:ℕ)=1 ∨ (t.order:ℕ)=2 ∨ (t.order:ℕ)=3 := by have := t.order.pos; omega
  rcases h with h | h | h <;> rw [h] <;> norm_num

#print axioms paidSpace_rank_le
#print axioms clockSeed_mem
#print axioms seedSquare_mem
#print axioms leg3_mem
#print axioms leg4_mem

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
