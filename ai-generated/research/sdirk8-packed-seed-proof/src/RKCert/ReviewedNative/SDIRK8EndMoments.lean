module

public import RKCert.ReviewedNative.SDIRK8EndLifts
public import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The reflected pairing in the six-column proof. Ordinary powers
are convenient for moving letters; only the two even centered
double-defect moments require arithmetic on the physical tableau. -/
namespace RKResearch.Certified.SDIRK8WordPackets

open scoped Matrix BigOperators

variable {K : Type*} [Field K]

def powerCol (x : Fin 10 → K) (n : ℕ) : Fin 10 → K := fun i => x i ^ n

def defectCol (x g : Fin 10 → K) (n : ℕ) : Fin 10 → K := fun i => g i*x i ^ n

theorem powerCol_succ (x : Fin 10 → K) (n : ℕ) :
    powerCol x (n+1) = powerCol x n * x := by
  funext i
  exact pow_succ _ _

theorem defectCol_succ (x g : Fin 10 → K) (n : ℕ) :
    defectCol x g (n+1) = defectCol x g n * x := by
  funext i
  simp only [defectCol, Pi.mul_apply, pow_succ, mul_assoc]

theorem powerCol_zero (x : Fin 10 → K) : powerCol x 0 = 1 := by
  funext i
  exact pow_zero _

theorem read_ladd (b u v w : Fin 10 → K) :
    read b (u+v) w = read b u w + read b v w := by
  simp only [read, dotProduct, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem read_radd (b u v w : Fin 10 → K) :
    read b u (v+w) = read b u v + read b u w := dotProduct_add _ _ _

theorem read_lsmul (b : Fin 10 → K) (c : K) (u v : Fin 10 → K) :
    read b (c • u) v = c * read b u v := by
  simp only [read, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem read_rsmul (b : Fin 10 → K) (c : K) (u v : Fin 10 → K) :
    read b u (c • v) = c * read b u v := by
  simp only [read, dotProduct_smul, smul_eq_mul]

variable {b x g : Fin 10 → K} {z : K}

/-- Convert the four centered moments by peeling one factor of x
at a time. Neither normalization by z nor a hypothesis on g is needed. -/
theorem raw_double_moments [CharZero K]
    (h : ∀ j : ℕ, j ≤ 3 → (∑ i, b i*(2*x i-z)^j*(g i.rev*g i)) = 0)
    (n : ℕ) (hn : n ≤ 3) :
    (∑ i, b i*(g i.rev*g i)*x i^n) = 0 := by
  let S (k j : ℕ) := ∑ i, b i*(g i.rev*g i)*x i^k*(2*x i-z)^j
  have vanish (k j : ℕ) (hj : k+j ≤ 3) : S k j = 0 := by
    induction k generalizing j with
    | zero =>
      refine Eq.trans ?_ (h j (by omega))
      exact Finset.sum_congr rfl fun _ _ => by ring
    | succ k ih =>
      apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
      calc
        _ = S k (j+1) + z*S k j := by
          simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ih (j+1) (by omega), ih j (by omega), mul_zero, mul_zero, add_zero]
  simpa only [S, pow_zero, mul_one] using vanish n 0 (by omega)

namespace PacketMoments

theorem symm_read (M : PacketMoments b x g z) (u v : Fin 10 → K) :
    read b u v = read b v u := by
  change (∑ i, b i*u i.rev*v i) = ∑ i, b i*v i.rev*u i
  calc
    _ = ∑ i : Fin 10, b i.rev*u i.rev.rev*v i.rev :=
      (Equiv.sum_comp (Fin.revPerm : Fin 10 ≃ Fin 10) (fun i => b i*u i.rev*v i)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [M.weight, Fin.rev_rev]
      ring

private theorem clock_read (M : PacketMoments b x g z) (u v : Fin 10 → K) :
    read b (u*x) v = z*read b u v - read b u (v*x) := by
  simp only [read, dotProduct, Pi.mul_apply, M.mirror, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem next_read (M : PacketMoments b x g z) (k n : ℕ) :
    read b (powerCol x (k+1)) (powerCol x n) =
      z*read b (powerCol x k) (powerCol x n) - read b (powerCol x k) (powerCol x (n+1)) := by
  rw [powerCol_succ x k, powerCol_succ x n]
  exact M.clock_read _ _

theorem zero_read (M : PacketMoments b x g z) (n : ℕ) (h : n ≤ 7) :
    read b (powerCol x 0) (powerCol x n) = z^n / ((n+1 : ℕ) : K) := by
  simpa only [read, dotProduct, powerCol, pow_zero, mul_one] using M.plain n h

private theorem cancel_read (M : PacketMoments b x g z)
    (D : ℕ → Fin 10 → K) (shift : ∀ k, D (k+1) = D k * x)
    (d : ℕ) (seed : ∀ n, n ≤ d → read b (D 0) (defectCol x g n) = 0)
    (k n : ℕ) (h : k+n ≤ d) : read b (D k) (defectCol x g n) = 0 := by
  induction k generalizing n with
  | zero => exact seed n (by omega)
  | succ k ih =>
    rw [shift k, M.clock_read, ← defectCol_succ, ih n (by omega),
      ih (n+1) (by omega), mul_zero, sub_zero]

theorem single_read (M : PacketMoments b x g z) (k n : ℕ) (h : k+n ≤ 5) :
    read b (powerCol x k) (defectCol x g n) = 0 := by
  refine M.cancel_read (powerCol x) (powerCol_succ x) 5 ?_ k n h
  intro j hj
  simpa only [read, dotProduct, powerCol, defectCol, pow_zero, mul_one, mul_assoc] using
    M.single j hj

theorem double_read (M : PacketMoments b x g z) (k n : ℕ) (h : k+n ≤ 3) :
    read b (defectCol x g k) (defectCol x g n) = 0 := by
  refine M.cancel_read (defectCol x g) (defectCol_succ x g) 3 ?_ k n h
  intro j hj
  simpa only [read, dotProduct, defectCol, pow_zero, mul_one, mul_assoc] using M.double j hj

/-- Adjacent beta-moment shift for the clock interval [0,z].
This is the model primitive adjoint, paid by pure moments alone. -/
theorem primitive_read [CharZero K] (M : PacketMoments b x g z)
    (k n : ℕ) (h : k+n ≤ 6) :
    read b (powerCol x (k+1)) (powerCol x n) / ((k+1 : ℕ) : K) =
      read b (powerCol x k) (powerCol x (n+1)) / ((n+1 : ℕ) : K) := by
  have nz (j : ℕ) : ((j+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have pay (j : ℕ) (hj : j ≤ 7) :
      ((j+1 : ℕ) : K)*read b (powerCol x 0) (powerCol x j) = z^j := by
    rw [M.zero_read j hj, mul_div_cancel₀ _ (nz j)]
  have shift (p q : ℕ) (hp : p+q ≤ 6) :
      ((p+1 : ℕ) : K)*read b (powerCol x p) (powerCol x (q+1)) =
      ((q+1 : ℕ) : K)*read b (powerCol x (p+1)) (powerCol x q) := by
    induction p generalizing q with
    | zero =>
      have h₀ := pay q (by omega)
      have h₁ := pay (q+1) (by omega)
      rw [M.next_read 0 q]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, pow_succ] at h₀ h₁ ⊢
      linear_combination h₁ - z*h₀
    | succ p ih =>
      have h₀ := ih q (by omega)
      have h₁ := ih (q+1) (by omega)
      have rec₁ := M.next_read p (q+1)
      rw [M.next_read (p+1) q]
      simp only [Nat.cast_add, Nat.cast_one] at h₀ h₁ ⊢
      linear_combination z*h₀ - h₁ + ((p : K)+1)*rec₁
  apply (div_eq_div_iff (nz k) (nz n)).mpr
  rw [mul_comm _ ((n+1 : ℕ) : K), mul_comm _ ((k+1 : ℕ) : K)]
  exact (shift k n h).symm

end PacketMoments

abbrev Col (K : Type*) := Fin 10 → K
abbrev Cell (K : Type*) := Col K × Col K

def pc (x : Col K) (n : ℕ) : Cell K :=
  (powerCol x n, (1 / ((n+1 : ℕ) : K)) • powerCol x (n+1))

def ec (x g : Col K) (n : ℕ) : Cell K := (defectCol x g n, 0)

def lc (x g : Col K) (a : K) (i : Bool) : Cell K :=
  (lift x g a i, fun k => primitiveLift a i (x k))

/-- Store a physical column and its model primitive together. The same
coordinates expand both entries, including the terms lost in the model. -/
theorem coordinates [CharZero K] (x g : Col K) (a : K) :
    lc x g a false = (-18 : K) • pc x 0 + (33 : K) • pc x 1 + (-19/2 : K) • pc x 2 +
      (-9 : K) • ec x g 0 + (2/3 : K) • pc x 3 + (17/6 : K) • ec x g 1 ∧
    lc x g a true = (-18*a) • pc x 0 + (18+15*a) • pc x 1 + (-(15+2*a)) • pc x 2 +
      (5*a) • ec x g 0 + (2 : K) • pc x 3 + (-5 : K) • ec x g 1 := by
  constructor <;> apply Prod.ext <;> funext i <;>
    norm_num [lc, pc, ec, lift, liftF, liftG, primitiveLift, powerCol, defectCol] <;> ring

end RKResearch.Certified.SDIRK8WordPackets
