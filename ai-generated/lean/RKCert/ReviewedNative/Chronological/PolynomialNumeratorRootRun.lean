module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Paid backward root runs force a linear numerator divisor -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial

private theorem no_paid_shifted_root_run
    {K : Type*} [Field K] {q : ℕ} (b : K[X]) (b₀ : b≠0) (deg : b.natDegree≤q)
    (units : ∀ k : ℕ, 0<k → k≤q+2 → (k:K)≠0) (x : K) :
    ¬(∀ k≤q, b.eval (x-(k:K))=0) := by
  classical
  intro all
  have cast_inj : Function.Injective (fun j : Fin (q+1) => (j.val:K)) := by
    intro i j eq
    change (i.val:K)=(j.val:K) at eq
    apply Fin.ext
    by_contra h
    rcases lt_or_gt_of_ne h with ij | ji
    · have nz := units (j.val-i.val) (by omega) (by have := j.isLt; omega)
      apply nz
      rw [Nat.cast_sub ij.le,eq,sub_self]
    · have nz := units (i.val-j.val) (by omega) (by have := i.isLt; omega)
      apply nz
      rw [Nat.cast_sub ji.le,eq,sub_self]
  let f : Fin (q+1) ↪ K := ⟨fun i => x-(i.val:K),fun i j h => cast_inj (sub_right_inj.mp h)⟩
  have inside : (Finset.univ.map f)⊆b.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots b₀).mpr (all i.val (Nat.le_of_lt_succ i.isLt))
  have many : q+1≤b.roots.toFinset.card := by
    simpa only [Finset.card_map,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card inside
  exact Nat.not_succ_le_self q (many.trans ((b.roots.toFinset_card_le.trans (card_roots' b)).trans deg))

/-- A nonzero numerator of paid degree cannot propagate its roots
backwards at nonzero parameters. The possible stops at one and at
a double zero would start a negative root run and are also
excluded. Only the root at zero, with multiplicity at most one,
is permitted. -/
theorem polynomial_dvd_X_of_paid_backward_roots
    {K : Type*} [Field K] [IsAlgClosed K] {q : ℕ}
    (b : K[X]) (b₀ : b≠0) (deg : b.natDegree≤q)
    (units : ∀ k : ℕ, 0<k → k≤q+2 → (k:K)≠0)
    (previous : ∀ x : K, x≠0 → x≠1 → b.eval x=0 → b.eval (x-1)=0)
    (atOne : b.eval 1=0 → b.eval (-1)=0)
    (twiceZero : (X^2 : K[X])∣b → b.eval (-1)=0) :
    (b∣(X : K[X])) := by
  classical
  have negative : b.eval (-1)≠0 := by
    intro first
    apply no_paid_shifted_root_run b b₀ deg units (-1)
    intro k hk
    induction k with
    | zero => simpa only [Nat.cast_zero,sub_zero] using first
    | succ k ih =>
      have now : b.eval ((-1:K)-(k:K))=0 := ih (Nat.le_of_succ_le hk)
      have eq : (-1:K)-(k:K)=-((k+1:ℕ):K) := by push_cast; ring
      have nz : (-1:K)-(k:K)≠0 := by
        rw [eq]
        exact neg_ne_zero.mpr (units (k+1) (by omega) (by omega))
      have notOne : (-1:K)-(k:K)≠1 := by
        intro a
        apply units (k+2) (by omega) (by omega)
        push_cast
        linear_combination -a
      have pred := previous _ nz notOne now
      rw [Nat.cast_succ,← sub_sub]
      exact pred
  have one : b.eval 1≠0 := fun e => negative (atOne e)
  have double : ¬(X^2 : K[X])∣b := fun e => negative (twiceZero e)
  have onlyZero (x : K) (z : b.eval x=0) : x=0 := by
    by_contra xNZ
    apply no_paid_shifted_root_run b b₀ deg units x
    have run (k : ℕ) : b.eval (x-(k:K))=0 ∧ x-(k:K)≠0 := by
      induction k with
      | zero => simpa only [Nat.cast_zero,sub_zero] using And.intro z xNZ
      | succ k ih =>
        have notOne : x-(k:K)≠1 := fun eq => one (eq ▸ ih.1)
        have n := previous _ ih.2 notOne ih.1
        rw [Nat.cast_succ,← sub_sub]
        exact ⟨n,sub_ne_zero.mpr notOne⟩
    exact fun k _ => (run k).1
  by_cases bUnit : IsUnit b
  · exact bUnit.dvd
  obtain ⟨x,xRoot⟩ := IsAlgClosed.exists_root b (mt Polynomial.isUnit_iff_degree_eq_zero.mpr bUnit)
  have x0 : x=0 := onlyZero x xRoot
  have b0 : b.eval 0=0 := by
    have e : b.eval x=0 := xRoot
    rwa [x0] at e
  obtain ⟨p,hp⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero b).trans b0)
  have unitP : IsUnit p := by
    by_contra noUnit
    obtain ⟨y,yRoot⟩ := IsAlgClosed.exists_root p (mt Polynomial.isUnit_iff_degree_eq_zero.mpr noUnit)
    have r : b.eval y=0 := by rw [hp,eval_mul,show p.eval y=0 from yRoot,mul_zero]
    have p0 : p.eval 0=0 := by
      have e : p.eval y=0 := yRoot
      rwa [onlyZero y r] at e
    obtain ⟨w,hw⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans p0)
    apply double
    exact ⟨w,by rw [hp,hw,pow_two,mul_assoc]⟩
  obtain ⟨v,hv⟩ := unitP.exists_right_inv
  exact ⟨v,by rw [hp,mul_assoc,hv,mul_one]⟩

end RKResearch.Certified.Graded.Chronological
