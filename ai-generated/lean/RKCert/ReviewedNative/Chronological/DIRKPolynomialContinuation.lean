module

public import Mathlib.Algebra.Polynomial.AlgebraMap

import RKCert.ReviewedNative.ComplementaryMoments
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

public section

/-! # The scalar polynomial continuation step for early DIRK gains

Paid live samples clear an affine denominator. Exact clock recurrence
then matches the resulting polynomial at every input, and its two
highest coefficients give the continuation parameters. The only rank
input is the stated failure of any lower-degree row fit.
-/
namespace RKResearch.Certified.Graded.Chronological

open Polynomial
open scoped BigOperators Polynomial

variable {K : Type*} [Field K]

private theorem coeff_translate_two {P : K[X]} {n : ℕ} (cap : P.natDegree ≤ n+1) :
    (P.comp (X+C 1)).coeff n = P.coeff n + ((n+1 : ℕ) : K)*P.coeff (n+1) := by
  have expansion := P.as_sum_range_C_mul_X_pow' (n := n+2) (by omega)
  calc
    _ = ∑ i ∈ Finset.range (n+2), P.coeff i * ((i.choose n : ℕ) : K) := by
      rw [congrArg (fun Q : K[X] => (Q.comp (X+C 1)).coeff n) expansion]
      simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff,
        coeff_C_mul, coeff_X_add_C_pow, one_pow, one_mul]
    _ = _ := by
      have zeros : (∑ i ∈ Finset.range n, P.coeff i * ((i.choose n : ℕ) : K)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, zeros]
      simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_succ_self_right]
      rw [mul_comm (P.coeff (n+1))]

private theorem coeff_translate_top {P : K[X]} {n : ℕ} (cap : P.natDegree ≤ n) :
    (P.comp (X+C 1)).coeff n = P.coeff n := by
  rw [coeff_translate_two (by omega), coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n+1),
    mul_zero, add_zero]

private theorem continuation_coefficients {q : ℕ} {R L : K[X]}
    (bound : L.natDegree ≤ q) (degree : R.natDegree = q+1) {y t b γ δ : K}
    (identity : X*(R-C b*L).comp (X+C 1) = (C γ+C δ*X)*(C y*R-C (t*b)*L)) :
    y*δ = 1 ∧
      (t*δ = 1 ∨ L.degree < (q : WithBot ℕ) → γ/δ = ((q+1 : ℕ) : K)) := by
  have lc : R.coeff (q+1) ≠ 0 := by
    rw [← degree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro z; simp [z] at degree)
  have read (n : ℕ) :
      (R.comp (X+C 1)).coeff n - b*(L.comp (X+C 1)).coeff n =
        γ*(y*R.coeff (n+1)-t*b*L.coeff (n+1)) +
          δ*(y*R.coeff n-t*b*L.coeff n) := by
    have form : (C γ+C δ*X)*(C y*R-C (t*b)*L) =
        C γ*(C y*R-C (t*b)*L) + X*(C δ*(C y*R-C (t*b)*L)) := by ring
    rw [form] at identity
    simpa only [coeff_X_mul, sub_comp, mul_comp, C_comp, coeff_sub, coeff_C_mul,
      coeff_add] using congrArg (fun P : K[X] => P.coeff (n+1)) identity
  have r₂ : R.coeff (q+1+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have l₁ : L.coeff (q+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have l₂ : L.coeff (q+1+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have top := read (q+1)
  rw [coeff_translate_top degree.le, coeff_translate_top (by omega : L.natDegree ≤ q+1),
    l₁, l₂, r₂] at top
  have clock : y*δ = 1 := by
    apply mul_right_cancel₀ lc
    linear_combination -top
  refine ⟨clock, fun condition => ?_⟩
  have correction : (t*δ-1)*(b*L.coeff q) = 0 := by
    rcases condition with eq | low
    · rw [eq, sub_self, zero_mul]
    · rw [coeff_eq_zero_of_degree_lt low, mul_zero, mul_zero]
  have second := read q
  rw [coeff_translate_two degree.le, coeff_translate_top bound, l₁] at second
  have ratio : γ*y = ((q+1 : ℕ) : K) := by
    apply mul_right_cancel₀ lc
    linear_combination -second - R.coeff q*clock + correction
  have nz : δ ≠ 0 := by intro z; simp [z] at clock
  apply (div_eq_iff nz).mpr
  calc
    γ = (γ*y)*δ := by rw [mul_assoc, clock, mul_one]
    _ = _ := by rw [ratio]

private theorem affine_shift_coprime {D : K[X]} (dnz : D ≠ 0)
    (deg : D.natDegree ≤ 1) {a : K} (anz : a ≠ 0) :
    IsCoprime (D.comp (X + C a)) D := by
  obtain ⟨g, j, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one deg
  by_cases gz : g = 0
  · have jnz : j ≠ 0 := fun jz => dnz (by simp [gz, jz])
    refine ⟨0, C j⁻¹, ?_⟩
    simp only [zero_mul, zero_add, gz, map_zero, zero_mul, zero_add]
    rw [← map_mul, inv_mul_cancel₀ jnz, map_one]
  · have moved : (C g * X + C j).comp (X + C a) = C g * X + C j + C (g*a) := by
      simp only [add_comp, mul_comp, C_comp, X_comp, map_mul]
      ring
    refine ⟨C (g*a)⁻¹, -C (g*a)⁻¹, ?_⟩
    rw [moved]
    calc
      _ = C (g*a)⁻¹ * C (g*a) := by ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero gz anz), map_one]

/-- A nonzero affine denominator cannot carry a pole through a nonzero
translation. Cancel the common denominator at polynomial level; no
evaluation point or row pivot is needed. -/
private theorem quotient_of_affine_shift
    {D F B U V Λ H Y : K[X]} {a : K} (anz : a ≠ 0)
    (dnz : D ≠ 0) (deg : D.natDegree ≤ 1)
    (cross : (F - U*D).comp (X+C a) * D = Λ*B * D.comp (X+C a))
    (bridge : H*B = Y*F - V*D) :
    ∃ R : K[X], F = D*R ∧
      (R ≠ 0 → D.natDegree + R.natDegree = F.natDegree) ∧
      H*(R-U).comp (X+C a) = Λ*(Y*R-V) := by
  have coprime := affine_shift_coprime dnz deg anz
  have divides : D.comp (X + C a) ∣ (F-U*D).comp (X+C a) :=
    coprime.dvd_of_dvd_mul_right (by rw [cross]; exact dvd_mul_left _ _)
  rw [dvd_comp_X_add_C_iff, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X] at divides
  have factor : D ∣ F := by
    simpa only [sub_add_cancel] using dvd_add divides (dvd_mul_left D U)
  obtain ⟨R, factor⟩ := factor
  have e : D*((R-U).comp (X+C a)) = Λ*B := by
    apply mul_right_cancel₀ (comp_X_add_C_ne_zero_iff.mpr dnz)
    rw [show F - U*D = (R-U)*D by rw [factor]; ring, mul_comp] at cross
    simpa only [mul_comm, mul_left_comm, mul_assoc] using cross
  refine ⟨R, factor, fun rnz => ?_, ?_⟩
  · rw [factor, natDegree_mul dnz rnz]
  · apply mul_right_cancel₀ dnz
    rw [factor] at bridge
    linear_combination H*e + Λ*bridge

/-- Clear both denominators before replacing the ratio. The only cancelled
field element here is the outgoing scalar sample, not a denominator or n. -/
private theorem clear_sample
    {n γ δ t b h y l l' q q' v v' z z' : K} (live : v' ≠ 0)
    (s : (y-n*h)*z = (t*b*l+n*q)*v)
    (s' : (y-(n+1)*h)*z' = (t*b*l'+(n+1)*q')*v')
    (clock : z' = y*z+b*(l'*v'-t*l*v))
    (model : n*v = (γ+δ*n)*v') :
    (t*b*l'+(n+1)*q'-b*l'*(y-(n+1)*h))*(y-n*h) =
      (γ+δ*n)*(y*q+t*b*h*l)*(y-(n+1)*h) := by
  apply mul_right_cancel₀ live
  linear_combination -(y-n*h)*s' + (y-n*h)*(y-(n+1)*h)*clock +
    y*(y-(n+1)*h)*s + (y*q+t*b*h*l)*(y-(n+1)*h)*model

/-- Match the actual and polynomial rows, including the last input.
There are m+2 samples, numbered 2 through m+3, and m+1 links.
The last link ends at the last sample. No sample weight need be nonzero. -/
private theorem match_samples {m p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : m+3 ≤ p)
    (R L F : K[X]) (y h t b γ δ : K) (v z : Fin (m+2) → K) :
    let x (k : Fin (m+2)) : K := ((k.val+2 : ℕ) : K)
    let D := C y-C h*X
    D ≠ 0 → F = D*R →
    X*(R-C b*L).comp (X+C 1) = (C γ+C δ*X)*(C y*R-C (t*b)*L) →
    (∀ k : Fin (m+2), D.eval (x k) * z k = F.eval (x k) * v k) →
    (∀ k : Fin (m+1), x k.castSucc * v k.castSucc =
      (γ+δ*x k.castSucc) * v k.succ) →
    (∀ k : Fin (m+1), z k.succ = y*z k.castSucc +
      b*(L.eval (x k.succ)*v k.succ - t*L.eval (x k.castSucc)*v k.castSucc)) →
    ∀ k : Fin (m+2), z k = R.eval (x k) * v k := by
  let x (k : Fin (m+2)) : K := ((k.val+2 : ℕ) : K)
  let D := C y - C h*X
  dsimp only
  intro dnz factor identity row model clock
  change D ≠ 0 at dnz
  change F = D*R at factor
  have indexPaid (k : Fin (m+2)) : k.val+2 ≤ p := by
    have hk := k.isLt
    omega
  have xnz (k : Fin (m+2)) : x k ≠ 0 := units _ (by omega) (indexPaid k)
  let e (k : Fin (m+2)) := z k - R.eval (x k)*v k
  have supported (k : Fin (m+2)) : D.eval (x k)*e k = 0 := by
    have a : D.eval (x k)*z k = F.eval (x k)*v k := row k
    rw [factor, eval_mul] at a
    dsimp only [e]
    rwa [mul_sub, sub_eq_zero, ← mul_assoc]
  by_cases yz : y = 0
  · have hnz : h ≠ 0 := fun hz => dnz (by simp [D, yz, hz])
    intro k
    apply sub_eq_zero.mp (show e k = 0 from ?_)
    have good : D.eval (x k) ≠ 0 := by
      simpa only [D, eval_sub, eval_mul, eval_C, eval_X, yz, zero_sub, neg_ne_zero] using
        mul_ne_zero hnz (xnz k)
    exact (mul_eq_zero.mp (supported k)).resolve_left good
  · have translation (k : Fin (m+1)) : x k.succ = x k.castSucc + 1 := by
      simp only [x, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have predicted (k : Fin (m+1)) :
        R.eval (x k.succ)*v k.succ = y*(R.eval (x k.castSucc)*v k.castSucc) +
          b*(L.eval (x k.succ)*v k.succ - t*L.eval (x k.castSucc)*v k.castSucc) := by
      have atSample := congrArg (eval (x k.castSucc)) identity
      simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_C, eval_add,
        ← translation k] at atSample
      apply mul_left_cancel₀ (xnz k.castSucc)
      have recurrence : x k.castSucc*v k.castSucc = (γ+δ*x k.castSucc)*v k.succ := model k
      linear_combination v k.succ*atSample -
        (y*R.eval (x k.castSucc)-t*b*L.eval (x k.castSucc))*recurrence
    have propagate (k : Fin (m+1)) : e k.succ = y * e k.castSucc := by
      have c : z k.succ = y*z k.castSucc +
          b*(L.eval (x k.succ)*v k.succ - t*L.eval (x k.castSucc)*v k.castSucc) := clock k
      dsimp only [e]
      linear_combination c - predicted k
    have geometric (k : Fin (m+2)) : e k = y ^ k.val * e 0 := by
      induction k using Fin.induction with
      | zero => simp
      | succ k ih => rw [propagate k, ih, Fin.val_succ, Fin.val_castSucc, pow_succ', mul_assoc]
    have xDistinct : Function.Injective x :=
      paid_natCast_injective units (fun k => k.val+2)
        (fun _ _ eq => Fin.ext (Nat.add_right_cancel eq)) indexPaid
    have Dcap : D.natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    obtain ⟨i, nz⟩ : ∃ k : Fin (m+2), D.eval (x k) ≠ 0 := by
      by_contra! all
      exact dnz (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ xDistinct all
        (Dcap.trans_lt (by simp)))
    have zi : e i = 0 := (mul_eq_zero.mp (supported i)).resolve_left nz
    have z0 : e 0 = 0 := (mul_eq_zero.mp ((geometric i).symm.trans zi)).resolve_left (pow_ne_zero _ yz)
    intro k
    apply sub_eq_zero.mp (show e k = 0 from ?_)
    rw [geometric, z0, mul_zero]

/-- Continue a sampled DIRK row across an affine denominator. There are
m+2 inputs at labels 2 through m+3; every row equation is required,
and the transitions run through the link into the final input.
The preceding independent rows supply the no-fit condition. The only
characteristic assumption is the stated finite unit window. -/
theorem polynomial_continuation {m p q : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : m+3 ≤ p)
    (L Q : K[X]) (hL : L.natDegree ≤ q) (hQ : Q.natDegree ≤ q) (y h t b γ δ : K)
    (v z : Fin (m+2) → K) (S : Finset (Fin (m+1))) (size : q+2 < S.card)
    (live : ∀ i ∈ S, v i.succ ≠ 0) (zeroClock : y = 0 → t*b*L.eval 0 ≠ 0) :
    let x (k : Fin (m+2)) : K := ((k.val+2 : ℕ) : K)
    let D := C y-C h*X
    let F := C (t*b)*L+X*Q
    (∀ k : Fin (m+2), D.eval (x k)*z k = F.eval (x k)*v k) →
    (∀ k : Fin (m+1), x k.castSucc*v k.castSucc = (γ+δ*x k.castSucc)*v k.succ) →
    (∀ k : Fin (m+1), z k.succ = y*z k.castSucc +
      b*(L.eval (x k.succ)*v k.succ-t*L.eval (x k.castSucc)*v k.castSucc)) →
    (∀ P : K[X], P.natDegree ≤ q → (∀ k, z k = P.eval (x k)*v k) → False) →
    h = 0 ∧ y*δ = 1 ∧
      ∃ R : K[X], R.natDegree = q+1 ∧ (∀ k, z k = R.eval (x k)*v k) ∧
        X*(R-C b*L).comp (X+C 1) = (C γ+C δ*X)*(C y*R-C (t*b)*L) ∧
        (t*δ = 1 ∨ L.degree < (q : WithBot ℕ) → γ/δ = ((q+1 : ℕ) : K)) := by
  let x (k : Fin (m+2)) : K := ((k.val+2 : ℕ) : K)
  let D := C y-C h*X
  let F := C (t*b)*L+X*Q
  let G := C y*Q + C (t*b*h)*L
  let Λ := C γ+C δ*X
  let U := C b*L
  change (∀ k, D.eval (x k)*z k = F.eval (x k)*v k) → _
  intro row model clock noFit
  have step (i : Fin (m+1)) : x i.succ = x i.castSucc + 1 := by
    simp only [x, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have xin : Function.Injective x :=
    paid_natCast_injective units (fun k => k.val+2) (fun _ _ e => Fin.ext (Nat.add_right_cancel e))
      (fun k => by have := k.isLt; omega)
  have count : q+2 < Fintype.card S := by simpa using size
  have addCap {P Q : K[X]} {d : ℕ} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
      (P+Q).natDegree ≤ d := (natDegree_add_le _ _).trans (max_le hp hq)
  have mulCap {P Q : K[X]} {d e : ℕ} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ e) :
      (P*Q).natDegree ≤ d+e := natDegree_mul_le.trans (add_le_add hp hq)
  have smulCap {P : K[X]} {d : ℕ} (a : K) (hP : P.natDegree ≤ d) :
      (C a*P).natDegree ≤ d := (natDegree_C_mul_le _ _).trans hP
  have linear (a : K) : (C a*X : K[X]).natDegree ≤ 1 := smulCap a (by simp)
  have dCap : D.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) (linear h))
  have fCap : F.natDegree ≤ q+1 :=
    addCap (smulCap _ (by omega : L.natDegree ≤ q+1))
      (by simpa only [Nat.add_comm 1 q] using mulCap (by simp : (X : K[X]).natDegree ≤ 1) hQ)
  have aCap : (F-U*D).natDegree ≤ q+1 :=
    (natDegree_sub_le _ _).trans (max_le fCap (mulCap (smulCap b hL) dCap))
  have bCap : (Λ*G).natDegree ≤ q+1 := by
    have u : Λ.natDegree ≤ 1 := addCap (by simp) (linear δ)
    have w : G.natDegree ≤ q := addCap (smulCap y hQ) (smulCap (t*b*h) hL)
    exact (mulCap u w).trans (by omega)
  have dnz : D ≠ 0 := by
    intro zero
    have yz : y = 0 := by simpa [D] using congrArg (eval (0 : K)) zero
    have fzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F
      (f := fun i : S => x i.val.succ) (xin.comp ((Fin.succ_injective _).comp Subtype.val_injective))
      (fun i => ?_) ((fCap.trans (by omega)).trans_lt count)
    · exact zeroClock yz (by simpa [F] using congrArg (eval (0 : K)) fzero)
    · have a := row i.val.succ
      rw [zero, eval_zero, zero_mul] at a
      exact (mul_eq_zero.mp a.symm).resolve_right (live _ i.property)
  have cross : (F-U*D).comp (X+C 1)*D = Λ*G*D.comp (X+C 1) := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : S => x i.val.castSucc) (xin.comp ((Fin.castSucc_injective _).comp Subtype.val_injective))
    · intro i
      have raw (j : Fin (m+2)) :
          (y-x j*h)*z j = (t*b*L.eval (x j)+x j*Q.eval (x j))*v j := by
        simpa only [D, F, eval_sub, eval_mul, eval_add, eval_C, eval_X, mul_comm h] using row j
      have next := raw i.val.succ
      have c : z i.val.succ = y*z i.val.castSucc +
          b*(L.eval (x i.val.succ)*v i.val.succ-t*L.eval (x i.val.castSucc)*v i.val.castSucc) :=
        clock i.val
      rw [step i.val] at next c
      have e := clear_sample (live _ i.property) (raw i.val.castSucc) next c (model i.val)
      simpa only [U, Λ, D, F, G, eval_mul, eval_comp, eval_add, eval_C, eval_X,
        eval_sub, mul_assoc, mul_comm h] using e
    · have shift (P : K[X]) : (P.comp (X+C 1)).natDegree ≤ P.natDegree := by
        exact natDegree_comp_le.trans (by rw [natDegree_X_add_C, mul_one])
      exact (max_le (mulCap ((shift _).trans aCap) dCap)
        (mulCap bCap ((shift _).trans dCap))).trans_lt count
  have bridge : (X : K[X])*G = C y*F-C (t*b)*L*D := by
    simp only [G, F, D, map_mul]
    ring
  obtain ⟨R, factor, quotientDegree, identity⟩ :=
    quotient_of_affine_shift one_ne_zero dnz dCap cross bridge
  have fits := match_samples units pay R L F y h t b γ δ v z dnz factor identity row model clock
  have large : q < R.natDegree := lt_of_not_ge (fun cap => noFit R cap fits)
  have rnz : R ≠ 0 := by intro z; simp [z] at large
  have total := (quotientDegree rnz).trans_le fCap
  have rDegree : R.natDegree = q+1 := by omega
  have hz : h = 0 := by
    by_contra hnz
    have d1 : D.natDegree = 1 := natDegree_eq_of_le_of_coeff_ne_zero dCap (by
      simpa only [D, coeff_sub, coeff_C_succ, coeff_C_mul, coeff_X_one,
        mul_one, zero_sub, neg_ne_zero] using hnz)
    omega
  obtain ⟨clockFactor, ratio⟩ := continuation_coefficients hL rDegree identity
  exact ⟨hz, clockFactor, R, rDegree, fits, identity, ratio⟩

end RKResearch.Certified.Graded.Chronological
