module
public import ERK12BetaWeightedWords
public import RKCert.ReviewedNative.ERK11BudgetFivePhysicalClock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative
open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

section Arbitrary
variable {ι : Type*} [Fintype ι]
variable {A : Matrix ι ι K} {b v : ι→K} {m p g k : ℕ}

/-- Both outer clock factors cost a grade and retain their exact paid
rising factorial, with no assumption on a Laurent denominator. -/
theorem beta_tap_two_reflected_clocks (ho : HasBetaOrder m p A b) (hv : v∈treeSpace A g)
    (pay : k+g+3≤p) :
    tap A b k (Ymap A (Ymap A v)) =
      ((m+k+1:ℕ):K)*((m+k+2:ℕ):K)*tap A b (k+2) v := by
  rw [beta_tap_one_reflected_clock ho _ (Ymap_mem_tree hv) (by omega),
    beta_tap_one_reflected_clock ho _ hv (by omega)]
  simp only [Nat.cast_add,Nat.cast_one]
  ring

/-- A native paid commutator read, from consecutive exact one-clock
identities: the scalar coefficient is `(m+k+2)-(m+k+1)-1`. -/
theorem beta_tap_clock_commutator (ho : HasBetaOrder m p A b) (hv : v∈treeSpace A g)
    (pay : k+g+3≤p) : tap A b k (clockCommutator A v)=0 := by
  simp only [clockCommutator,map_sub,←tap_succ]
  rw [beta_tap_one_reflected_clock ho v hv (by omega),
    beta_tap_one_reflected_clock ho _ (mat_treeSpace A g hv) (by omega)]
  rw [←tap_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  ring

theorem beta_tap_clock_commutator_one (ho : HasBetaOrder m p A b) (hv : v∈treeSpace A g)
    (pay : k+g+4≤p) : tap A b k (Ymap A (clockCommutator A v))=0 := by
  rw [beta_tap_one_reflected_clock ho _ (clockCommutator_mem_tree hv) (by omega),
    beta_tap_clock_commutator ho hv (by omega),mul_zero]

theorem beta_tap_clock_commutator_two (ho : HasBetaOrder m p A b) (hv : v∈treeSpace A g)
    (pay : k+g+5≤p) : tap A b k (Ymap A (Ymap A (clockCommutator A v)))=0 := by
  rw [beta_tap_two_reflected_clocks ho (clockCommutator_mem_tree hv) (by omega),
    beta_tap_clock_commutator ho hv (by omega),mul_zero]

end Arbitrary

section Finite
variable {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b v : Fin s→K}
variable {m n L g p q j : ℕ}

lemma beta_tap_cyclic_one_clock (ho : HasBetaOrder m p A b) (hv : v∈treeSpace A g)
    (fee : q+j+g+2≤p) :
    tap A b q (Ymap A (η A v j))=((m+q+1:ℕ):K)*tap A b (q+j+1) v := by
  rw [beta_tap_one_reflected_clock ho _ (pow_mem_tree g j hv) (by omega),tap_then_pow]
  rw [show q+1+j=q+j+1 by omega]

lemma beta_tap_cyclic_two_clocks (ho : HasBetaOrder m p A b) (hv : v∈treeSpace A g)
    (fee : q+j+g+3≤p) :
    tap A b q (Ymap A (Ymap A (η A v j)))=
      ((m+q+1:ℕ):K)*((m+q+2:ℕ):K)*tap A b (q+j+2) v := by
  rw [beta_tap_two_reflected_clocks ho (pow_mem_tree g j hv) (by omega),tap_then_pow]
  rw [show q+2+j=q+j+2 by omega]

lemma beta_tap_two_clock_at_penultimate (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m p A b)
    (hn : n+L+1=s) (fee : g+L+1≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (eq : q+j+1=L) :
    let u := physicalY A (n+j)
    let w := physicalY A (n+j+1)
    tap A b q (Ymap A (Ymap A (η A v j))) =
      ((m+q+1:ℕ):K)*(u+w)*tap A b L v-u*w*tap A b (L-1) v := by
  dsimp only
  have Z := ((h.pow ha j).Y_two_head (A:=A) (by omega)).tap_zero (b:=b) ha q (by omega)
  rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,tap_then_pow,
    beta_tap_cyclic_one_clock ho hv (by omega),eq,show q+j=L-1 by omega] at Z
  linear_combination Z

/-- Equal adjacent physical clocks already remove the second coordinate
of `(Y-y_j)η_j`, and the paid output gives the exact adjacent equation. -/
theorem beta_equal_actual_adjacent_paid (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m p A b)
    (hn : n+L+1=s) (fee : g+L+1≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (lt : j<L)
    (eq : physicalY A (n+j)=physicalY A (n+j+1)) :
    ((m+(L-j):ℕ):K)*tap A b L v=physicalY A (n+j)*tap A b (L-1) v := by
  have z : LateAt (n+j+2) (Ymap A (η A v j)-physicalY A (n+j)•η A v j) := by
    rw [physicalY_at A (n+j) (by omega)] at eq ⊢
    rw [physicalY_at A (n+j+1) (by omega)] at eq
    exact (h.pow ha j).diag_sub_head_equal _ (by omega) eq
  have a := z.tap_zero (b:=b) ha (L-j-1) (by omega)
  rw [map_sub,map_smul,smul_eq_mul,tap_then_pow,beta_tap_cyclic_one_clock ho hv (by omega),
    show L-j-1+j+1=L by omega,show L-j-1+j=L-1 by omega,
    show m+(L-j-1)+1=m+(L-j) by omega,sub_eq_zero] at a
  exact a

theorem beta_no_actual_adjacent_endpoints (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder m p A b)
    (hn : n+L+1=s) (fee : g+L+1≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (lt : j<L) (live : tap A b L v≠0) :
    ¬ (physicalY A (n+j)=0 ∧ physicalY A (n+j+1)=0) := by
  rintro ⟨a,z⟩
  have q := beta_equal_actual_adjacent_paid ha ho hn fee hv h lt (a.trans z.symm)
  rw [a,zero_mul] at q
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) live) q


end Finite

#print axioms beta_tap_two_reflected_clocks
#print axioms beta_tap_clock_commutator_two
#print axioms beta_tap_cyclic_one_clock
#print axioms beta_tap_two_clock_at_penultimate
#print axioms beta_equal_actual_adjacent_paid

end
end RKResearch.Certified.Graded.WeightedNative
end
