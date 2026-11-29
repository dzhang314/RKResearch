module
public import RKCert.ReviewedNative.ERK11PaidPrefixProfiles
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact one- and two-clock commutator payments directly from `HasOrder` -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
variable {A : Matrix ι ι K} {b v : ι → K} {p g k : ℕ}

abbrev Ymap (A : Matrix ι ι K) : (ι → K) →ₗ[K] (ι → K) := diag (reflectedClock A)

def clockCommutator (A : Matrix ι ι K) (v : ι → K) : ι → K :=
  mat A (Ymap A v)-Ymap A (mat A v)-mat A (mat A v)

lemma Ymap_mem_tree (hv : v∈treeSpace A g) : Ymap A v∈treeSpace A (g+1) := by
  have e : Ymap A v=v-diag (nodes A) v := by
    ext i
    simp [Ymap,reflectedClock,sub_mul]
  rw [e]
  exact (treeSpace A (g+1)).sub_mem (treeSpace_mono A (by omega) hv) (diag_treeSpace A g hv)

lemma clockCommutator_mem_tree (hv : v∈treeSpace A g) :
    clockCommutator A v∈treeSpace A (g+2) := by
  exact (treeSpace A (g+2)).sub_mem ((treeSpace A (g+2)).sub_mem
    (mat_treeSpace A (g+1) (Ymap_mem_tree hv))
    (Ymap_mem_tree (mat_treeSpace A g hv)))
    (mat_treeSpace A (g+1) (mat_treeSpace A g hv))

/-- Both outer clock factors cost a grade and retain their exact paid
falling factorial, with no assumption on a Laurent denominator. -/
theorem tap_two_reflected_clocks (ho : HasOrder p A b) (hv : v∈treeSpace A g)
    (pay : k+g+3≤p) :
    tap A b k (Ymap A (Ymap A v)) =
      ((k+1:ℕ):K)*((k+2:ℕ):K)*tap A b (k+2) v := by
  rw [tap_one_reflected_clock ho _ (Ymap_mem_tree hv) (by omega),
    tap_one_reflected_clock ho _ hv (by omega)]
  simp only [Nat.cast_add,Nat.cast_one]
  ring

/-- A native paid commutator read, from consecutive exact one-clock
identities: the scalar coefficient is `(k+2)-(k+1)-1`. -/
theorem tap_clock_commutator (ho : HasOrder p A b) (hv : v∈treeSpace A g)
    (pay : k+g+3≤p) : tap A b k (clockCommutator A v)=0 := by
  simp only [clockCommutator,map_sub,←tap_succ]
  rw [tap_one_reflected_clock ho v hv (by omega),
    tap_one_reflected_clock ho _ (mat_treeSpace A g hv) (by omega)]
  rw [←tap_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  ring

theorem tap_clock_commutator_one (ho : HasOrder p A b) (hv : v∈treeSpace A g)
    (pay : k+g+4≤p) : tap A b k (Ymap A (clockCommutator A v))=0 := by
  rw [tap_one_reflected_clock ho _ (clockCommutator_mem_tree hv) (by omega),
    tap_clock_commutator ho hv (by omega),mul_zero]

theorem tap_clock_commutator_two (ho : HasOrder p A b) (hv : v∈treeSpace A g)
    (pay : k+g+5≤p) : tap A b k (Ymap A (Ymap A (clockCommutator A v)))=0 := by
  rw [tap_two_reflected_clocks ho (clockCommutator_mem_tree hv) (by omega),
    tap_clock_commutator ho hv (by omega),mul_zero]

end
end RKResearch.Certified.Graded.ERK11BudgetFive
