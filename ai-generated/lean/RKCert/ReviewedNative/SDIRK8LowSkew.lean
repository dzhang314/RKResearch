module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace RKResearch.Certified.Graded

open scoped BigOperators

private theorem observe_powers {ι K : Type _} [Fintype ι] [CommSemiring K]
    {m : ℕ} (c : Fin m → K) (b x : ι → K) (d : ℕ) :
    (∑ i, ∑ j : Fin m, c j * (b i * x i ^ (j.val+d))) =
      ∑ j : Fin m, c j * (∑ i, b i * x i ^ (j.val+d)) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ (c j)).symm)

/-- The four prescribed low increment columns have symmetric reflected reads
from pure moments through four, single-defect moments through three, and the
constant double-defect moment. No matrix or actual tableau is assumed. -/
theorem reflected_low_increment_symmetric {ι K : Type _} [Fintype ι]
    [Field K] [CharZero K] (σ : ι ≃ ι) (inv : Function.Involutive σ)
    (b x g : ι → K) (z : K) (hb : ∀ i, b (σ i) = b i)
    (hx : ∀ i, x (σ i) = z-x i)
    (pure : ∀ n : ℕ, n ≤ 4 → (∑ i, b i*x i^n) = z^n / ((n+1 : ℕ) : K))
    (single : ∀ n : ℕ, n ≤ 3 → (∑ i, b i*g i*x i^n) = 0)
    (G0 : (∑ i, b i*(g (σ i)*g i)) = 0)
    (T R : ι → Fin 4 → K)
    (hT : ∀ i, T i = ![1, x i, x i^2, g i])
    (hA : ∀ i, (fun k => T i k + R i k) =
      let a := (3-x i)/2
      ![x i, (x i^2+g i)/2, (x i^3+(x i+a)*g i)/3, a*g i])
    (k l : Fin 4) :
    (∑ i, b i*T (σ i) k*R i l) = ∑ i, b i*T (σ i) l*R i k := by
  classical
  let D (i : ι) := b i*(g (σ i)*g i)
  have hD (i : ι) : D (σ i) = D i := by
    dsimp only [D]
    rw [hb i, inv i, mul_comm (g i) (g (σ i))]
  have zeroD : (∑ i, D i) = 0 := G0
  have firstD : (∑ i, D i*x i) = 0 := by
    let q := ∑ i, D i*x i
    have flip : q = z*(∑ i, D i)-q := calc
      q = ∑ i, D (σ i)*x (σ i) := (σ.sum_comp (fun i => D i*x i)).symm
      _ = ∑ i, (z*D i-D i*x i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hD i, hx i]
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.mul_sum, q]
    rw [zeroD, mul_zero, zero_sub] at flip
    have hq : (2 : K)*q = 0 := by
      rw [two_mul, congrArg (fun a : K => a+q) flip, neg_add_cancel]
    exact (mul_eq_zero.mp hq).resolve_left (by norm_num)
  have p4 (n : Fin 4) :
      (∑ i, b i*x i^(n.val+1)) = z^(n.val+1) / ((n.val+1+1 : ℕ) : K) :=
    pure (n.val+1) (Nat.succ_le_of_lt n.isLt)
  have h4 (n : Fin 4) : (∑ i, (b i*g i)*x i^(n.val+0)) = 0 := by
    simpa only [Nat.add_zero] using single n.val (Nat.le_of_lt_succ n.isLt)
  have d2 (n : Fin 2) : (∑ i, D i*x i^(n.val+0)) = 0 := by
    fin_cases n
    · simpa using zeroD
    · simpa using firstD
  have finish (f e : ι → K) (p h : Fin 4 → K) (d : Fin 2 → K)
      (paid : (∑ j : Fin 4, p j*(z^(j.val+1)/((j.val+1+1 : ℕ) : K))) = 0)
      (pt : ∀ i, f i-e i =
        (∑ j : Fin 4, p j*(b i*x i^(j.val+1))) +
        (∑ j : Fin 4, h j*((b i*g i)*x i^(j.val+0))) +
        (∑ j : Fin 2, d j*(D i*x i^(j.val+0)))) :
      (∑ i, f i) = ∑ i, e i := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i, ((∑ j : Fin 4, p j*(b i*x i^(j.val+1))) +
          (∑ j : Fin 4, h j*((b i*g i)*x i^(j.val+0))) +
          (∑ j : Fin 2, d j*(D i*x i^(j.val+0)))) :=
        Finset.sum_congr rfl (fun i _ => pt i)
      _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, observe_powers p b x 1,
          observe_powers h (fun i => b i * g i) x 0, observe_powers d D x 0]
        have hz : (∑ j : Fin 4, h j * (∑ i, (b i*g i)*x i^(j.val+0))) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [h4 j, mul_zero]
        have dz : (∑ j : Fin 2, d j * (∑ i, D i*x i^(j.val+0))) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [d2 j, mul_zero]
        rw [hz, dz, add_zero, add_zero]
        simpa only [p4] using paid
  let read (u v : ι → K) := ∑ i, b i*u (σ i)*v i
  have sym (u v : ι → K) : read u v = read v u := calc
    read u v = ∑ i, b (σ i)*u (σ (σ i))*v (σ i) :=
      (σ.sum_comp (fun i => b i*u (σ i)*v i)).symm
    _ = read v u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i, inv i]
      ring
  let U (k : Fin 4) (i : ι) := T i k
  let V (k : Fin 4) (i : ι) := T i k + R i k
  have u (i : ι) (j : Fin 4) :
      U j i = (![1, x i, x i^2, g i] : Fin 4 → K) j := congrFun (hT i) j
  have v (i : ι) (j : Fin 4) :
      V j i = (let a := (3-x i)/2
        ![x i, (x i^2+g i)/2, (x i^3+(x i+a)*g i)/3, a*g i]) j := congrFun (hA i) j
  have six (j m : Fin 4) (lt : j < m) : read (U j) (V m) = read (U m) (V j) := by
    fin_cases j <;> fin_cases m <;> simp at lt
    · apply finish (p := ![-z,3/2,0,0]) (h := ![1/2,0,0,0]) (d := ![0,0])
      · norm_num [Fin.sum_univ_four]
        ring
      · intro i
        simp only [Fin.sum_univ_four, Fin.sum_univ_two]
        simp [u, v, hx]
        ring
    · apply finish (p := ![-(z^2),2*z,-(2/3),0]) (h := ![1/2,1/6,0,0]) (d := ![0,0])
      · norm_num [Fin.sum_univ_four]
        ring
      · intro i
        simp only [Fin.sum_univ_four, Fin.sum_univ_two]
        simp [u, v, hx]
        ring
    · change read (U 0) (V 3) = read (U 3) (V 0)
      rw [sym (U 3) (V 0)]
      apply finish (p := ![0,0,0,0]) (h := ![3/2-z,1/2,0,0]) (d := ![0,0])
      · simp [Fin.sum_univ_four]
      · intro i
        simp only [Fin.sum_univ_four, Fin.sum_univ_two]
        simp [u, v, hx]
        ring
    · apply finish (p := ![0,-(z^2)/2,4*z/3,-(5/6)])
        (h := ![-(z^2)/2+z/2,(7*z-3)/6,-(2/3),0]) (d := ![0,0])
      · norm_num [Fin.sum_univ_four]
        ring
      · intro i
        simp only [Fin.sum_univ_four, Fin.sum_univ_two]
        simp [u, v, hx]
        ring
    · change read (U 1) (V 3) = read (U 3) (V 1)
      rw [sym (U 3) (V 1)]
      apply finish (p := ![0,0,0,0])
        (h := ![(3-z)*z/2,-(3-z)/2,0,0]) (d := ![-(1/2),0])
      · simp [Fin.sum_univ_four]
      · intro i
        simp only [Fin.sum_univ_four, Fin.sum_univ_two]
        simp [u, v, hx, D]
        ring
    · change read (U 2) (V 3) = read (U 3) (V 2)
      rw [sym (U 3) (V 2)]
      apply finish (p := ![0,0,0,0])
        (h := ![z^2*(9-2*z)/6,(3*z^2-18*z)/6,3/2,-(1/6)]) (d := ![-(z+3)/6,1/6])
      · simp [Fin.sum_univ_four]
      · intro i
        simp only [Fin.sum_univ_four, Fin.sum_univ_two]
        simp [u, v, hx, D]
        ring
  have all (j m : Fin 4) : read (U j) (V m) = read (U m) (V j) := by
    rcases lt_trichotomy j m with h | rfl | h
    · exact six j m h
    · rfl
    · exact (six m j h).symm
  have dec (j m : Fin 4) :
      read (U j) (V m) = read (U j) (U m) + (∑ i, b i*T (σ i) j*R i m) := by
    simp only [read, U, V, mul_add, Finset.sum_add_distrib]
  have out := all k l
  rw [dec k l, dec l k, ← sym (U k) (U l)] at out
  exact add_left_cancel out

end RKResearch.Certified.Graded
