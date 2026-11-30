module
public import RKCert.ReviewedNative.ERK11PaidPrefixProfiles
public import RKCert.ReviewedNative.ClockBlockDetection
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact finite clock charges and moment detection -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Polynomial
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

abbrev clockMoment (b y w : Fin s→K) (q : ℕ) : K := row b (fun i=>y i^q*w i)

/-- The actual physical subvector on one clock class. -/
def clockPart (y : Fin s→K) (z : K) (w : Fin s→K) : Fin s→K := by
  classical
  exact fun i=>if y i=z then w i else 0

def clockCharge (b y w : Fin s→K) (z : K) : K := row b (clockPart y z w)

def charged (b y w : Fin s→K) : Finset K := by
  classical
  exact (Finset.univ.image y).filter (fun z=>z≠0 ∧ clockCharge b y w z≠0)

lemma clockPart_mem {y : Fin s→K} {W : Submodule K (Fin s→K)}
    (inv : ∀ v∈W,diag y v∈W) {w : Fin s→K} (hw : w∈W) (z : K) : clockPart y z w∈W := by
  classical
  have e := clock_function_mem inv (fun t : K => if t=z then 1 else 0) hw
  convert e using 1
  ext i
  by_cases eq : y i=z <;> simp [clockPart,eq]

lemma component_clockMoment (b y w : Fin s→K) (q : ℕ) (z : K) :
    clockMoment b y (clockPart y z w) q=clockCharge b y w z*z^q := by
  classical
  simp only [clockMoment,clockCharge,row_apply,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ye : y i=z <;> simp [clockPart,ye]
  ring

lemma grouped_clockMoments (b y w : Fin s→K) {q : ℕ} (pos : 0<q) :
    clockMoment b y w q = ∑ z∈charged b y w, clockCharge b y w z*z^q := by
  classical
  let S : Finset K := Finset.univ.image y
  have expanded : clockMoment b y w q = ∑ z∈S,clockCharge b y w z*z^q := by
    simp only [clockMoment,clockCharge,row_apply,dotProduct,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (y i)]
    · simp [clockPart]
      ring
    · intro z hz ne
      simp [clockPart,Ne.symm ne]
    · intro no
      exact (no (Finset.mem_image_of_mem y (Finset.mem_univ i))).elim
  rw [expanded]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz absent
  by_cases zz : z=0
  · rw [zz,zero_pow pos.ne',mul_zero]
  · have zero : clockCharge b y w z=0 := by
      by_contra h
      exact absent (Finset.mem_filter.mpr ⟨hz,zz,h⟩)
    rw [zero,zero_mul]

/-- Consecutive powers at finite distinct nonzero clocks detect all
individual charges, via exact Lagrange interpolation. -/
theorem clock_power_detect (S : Finset K) (c : K→K) (r a : ℕ)
    (cap : S.card≤r) (nz : ∀ z∈S,z≠0)
    (test : ∀ e<r,∑ z∈S,c z*z^(a+e)=0) : ∀ z∈S,c z=0 := by
  classical
  intro x hx
  let P := Lagrange.basis S id x
  have deg : P.natDegree<r := by
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hx]
    have h := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have t : (∑ z∈S,c z*z^a*P.eval z)=0 := by
    rw [P.as_sum_range' r deg]
    simp only [eval_finsetSum,eval_monomial,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have e (z : K) : c z*z^a*(P.coeff i*z^i) = P.coeff i*(c z*z^(a+i)) := by rw [pow_add]; ring
    simp_rw [e,←Finset.mul_sum]
    rw [test i (Finset.mem_range.mp hi),mul_zero]
  rw [Finset.sum_eq_single x,
    show P.eval x=1 from Lagrange.eval_basis_self (Set.injOn_id _) hx,mul_one] at t
  · exact (mul_eq_zero.mp t).resolve_right (pow_ne_zero a (nz x hx))
  · intro z hz ne
    rw [show P.eval z=0 from Lagrange.eval_basis_of_ne (v:=id) (Ne.symm ne) hz,mul_zero]
  · intro no
    exact (no hx).elim

variable [CharZero K] {A : Matrix (Fin s) (Fin s) K} {b w : Fin s→K} {p g q : ℕ}

/-- Grouped moments and actual unary taps agree at the precise rooted
size, without requiring individual separate nonzero weights. -/
theorem native_clockMoment (ho : HasOrder p A b) (hw : w∈treeSpace A g) (fee : q+g+1≤p) :
    clockMoment b (reflectedClock A) w q=(q.factorial:K)*tap A b q w := by
  rw [←reflectedProbe_factorial_tap ho q g w hw fee]
  simp only [clockMoment,reflectedProbe,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end RKResearch.Certified.Graded.ERK11BudgetFive
