module
public import RKCert.ReviewedNative.ExtrapolationCancellationDual
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.ExtrapolationChebyshev
open Polynomial Polynomial.Chebyshev
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

noncomputable abbrev t (n : ℕ) (x : K) := (T K (n:ℤ)).eval x

theorem step (n : ℕ) (x : K) : t (n+2) x=2*x*t (n+1) x-t n x := by
  simpa [t] using congrArg (eval x) (T_add_two K (n:ℤ))

theorem energy (n : ℕ) (x : K) :
    t n x^2+t (n+1) x^2-2*x*t n x*t (n+1) x=1-x^2 := by
  induction n with
  | zero => simp [t]; ring
  | succ n ih =>
    change t (n+1) x^2+t (n+2) x^2-2*x*t (n+1) x*t (n+2) x=_
    rw [step]
    linear_combination ih

theorem interval (n : ℕ) (x : K) (hl : -1≤x) (hu : x≤1) :
    |t n x|≤1 := by
  rcases eq_or_lt_of_le hu with h | h
  · subst x
    simp [t,T_eval_one]
  rcases eq_or_lt_of_le hl with h' | h'
  · rw [← h']
    simp [t]
  have hx : 0<1-x^2 := by
    nlinarith [mul_pos (show 0<1-x by linarith) (show 0<1+x by linarith)]
  by_contra! hn
  have ht : 1<t n x^2 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|t n x|-1)]
  have hp := mul_pos hx (sub_pos.mpr ht)
  nlinarith [energy n x,sq_nonneg (t (n+1) x-x*t n x)]

/-- Both the value and the first difference grow at least quadratically
and linearly, respectively, outside the approximation interval. -/
theorem growth_pair (n : ℕ) (x : K) (hx : 1≤x) :
    1+(n:K)^2*(x-1)≤t n x ∧
      (2*(n:K)+1)*(x-1)≤t (n+1) x-t n x := by
  induction n with
  | zero => simp [t]
  | succ n ih =>
    push_cast
    have h1 : 1+((n:K)+1)^2*(x-1)≤t (n+1) x := by
      nlinarith only [ih.1,ih.2]
    have h2 : 1≤t (n+1) x :=
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx))).trans h1
    refine ⟨h1,?_⟩
    change (2*((n:K)+1)+1)*(x-1)≤t (n+2) x-t (n+1) x
    rw [step]
    nlinarith only [ih.2,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h2)]

theorem growth (n : ℕ) (x : K) (hx : 1≤x) :
    1+(n:K)^2*(x-1)≤t n x := (growth_pair n x hx).1

/-- Removing nodes by a bounded mask polynomial leaves a Chebyshev
certificate on the surviving interval. -/
theorem masked_certificate (m d : ℕ) (hm : 0<m) (x w : Fin m→K)
    (Q F : K[X]) (hQ : Q.natDegree+d<m) (hF : F.natDegree≤1)
    (hQ0 : Q.eval 0=1) (hF0 : 1≤F.eval 0)
    (hw : ∀ k<m, ∑ i,w i*x i^k=if k=0 then 1 else 0)
    (hb : ∀ i, Q.eval (x i)=0 ∨
      (|Q.eval (x i)|≤1 ∧ -1≤F.eval (x i) ∧ F.eval (x i)≤1)) :
    1+(d:K)^2*(F.eval 0-1)≤∑ i,|w i| := by
  let P := Q*(T K (d:ℤ)).comp F
  have hdeg : ((T K (d:ℤ)).comp F).natDegree≤d := by
    apply natDegree_comp_le.trans
    rw [natDegree_T,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left d hF).trans_eq (Nat.mul_one d)
  have hp : P.natDegree<m := (natDegree_mul_le.trans (Nat.add_le_add_left hdeg _)).trans_lt hQ
  have hb' (i : Fin m) : |P.eval (x i)|≤1 := by
    simp only [P,eval_mul,eval_comp,abs_mul]
    rcases hb i with hz | ⟨hq,hl,hu⟩
    · simp [hz]
    · exact (mul_le_mul hq (interval d _ hl hu) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have h := ExtrapolationCancellationDual.certificate m hm x w P hp hw hb'
  simp only [P,eval_mul,eval_comp,hQ0,one_mul] at h
  exact (growth d _ hF0).trans ((le_abs_self _).trans h)

end RKResearch.Certified.ExtrapolationChebyshev
