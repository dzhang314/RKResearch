module
public import RKCert.ReviewedNative.ExtrapolationCancellationDual
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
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

/-- A window containing the nodes not paid for by the mask gives a finite
condition-number lower bound. No integer-grid assumption is needed. -/
theorem tail_interval (m d : ℕ) (hm : 0<m) (x w : Fin m→K)
    (S : Finset (Fin m)) (hd : S.card+d<m) (a b : K)
    (ha : 0<a) (hab : a<b)
    (hS : ∀ i∈S,b≤x i)
    (hI : ∀ i∉S,a≤x i ∧ x i≤b)
    (hw : ∀ k<m, ∑ i,w i*x i^k=if k=0 then 1 else 0) :
    2*(d:K)^2*a≤(b-a)*((∑ i,|w i|)-1) := by
  classical
  let Q : K[X] := ∏ i∈S, (1-Polynomial.C ((x i)⁻¹)*X)
  let F : K[X] := Polynomial.C ((b+a)/(b-a))-Polynomial.C (2/(b-a))*X
  have hba : 0<b-a := sub_pos.mpr hab
  have hdegQ : Q.natDegree≤S.card := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ i∈S, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        apply (natDegree_sub_le _ _).trans
        exact max_le (by simp) (by exact (natDegree_C_mul_le _ _).trans (by simp))
      _ = S.card := by simp
  have hdegF : F.natDegree≤1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have hQ0 : Q.eval 0=1 := by
    simp [Q,eval_prod]
  have hFe (y : K) : F.eval y=(b+a-2*y)/(b-a) := by
    simp [F,div_eq_mul_inv]; ring
  have hF0 : 1≤F.eval 0 := by
    rw [hFe,le_div_iff₀ hba]
    linarith
  have hb (i : Fin m) : Q.eval (x i)=0 ∨
      (|Q.eval (x i)|≤1 ∧ -1≤F.eval (x i) ∧ F.eval (x i)≤1) := by
    simp only [Q,eval_prod,eval_sub,eval_mul,eval_one,eval_C,eval_X]
    by_cases hi : i∈S
    · left
      apply Finset.prod_eq_zero hi
      rw [inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le (ha.trans hab) (hS i hi)))]
      ring
    · right
      have hxi := hI i hi
      have hl (j : Fin m) (hj : j∈S) : 0≤(x j)⁻¹*x i := by
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt ((ha.trans hab).trans_le (hS j hj)))) (ha.le.trans hxi.1)
      have hu (j : Fin m) (hj : j∈S) : (x j)⁻¹*x i≤1 := by
        rw [mul_comm,← div_eq_mul_inv,div_le_one (lt_of_lt_of_le (ha.trans hab) (hS j hj))]
        exact hxi.2.trans (hS j hj)
      refine ⟨?_,?_,?_⟩
      · rw [abs_of_nonneg (Finset.prod_nonneg (fun j hj=>sub_nonneg.mpr (hu j hj)))]
        exact Finset.prod_le_one₀ (fun j hj=>sub_nonneg.mpr (hu j hj)) (fun j hj=>by linarith [hl j hj])
      · rw [hFe,le_div_iff₀ hba]
        nlinarith [hxi.2]
      · rw [hFe,div_le_iff₀ hba]
        linarith [hxi.1]
  have hh := masked_certificate m d hm x w Q F
    (lt_of_le_of_lt (Nat.add_le_add_right hdegQ _) hd) hdegF hQ0 hF0 hw hb
  rw [hFe] at hh
  have he : (b+a-2*(0:K))/(b-a)-1=2*a/(b-a) := by
    field_simp <;> ring
  rw [he] at hh
  have hh' : (d:K)^2*(2*a/(b-a))≤(∑ i,|w i|)-1 := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hba] at hh'
  convert hh' using 1 <;> ring

/-- Inverse-square extrapolation nodes, with a fraction of each branch
allowed to meet at a shared stage, satisfy the finite stage-cost inequality. -/
theorem inverse_square_tail (m d : ℕ) (hm : 0<m) (j w alpha : Fin m→K)
    (S : Finset (Fin m)) (hd : S.card+d<m) (q J : K)
    (hq : 0<q) (hqJ : q<J) (hj : ∀ i,0<j i)
    (hS : ∀ i∈S,j i≤q)
    (hI : ∀ i∉S,q≤j i ∧ j i≤J)
    (hAlpha : ∀ i,alpha i≤1/4)
    (hw : ∀ k<m, ∑ i,w i*(((j i)^2)⁻¹)^k=if k=0 then 1 else 0) :
    (3/2:K)*(d:K)^2*q^2 ≤
      (J^2-q^2)*(((∑ i,(1-alpha i)*|w i|)+|∑ i,alpha i*w i|)-1) := by
  let x : Fin m→K := fun i => ((j i)^2)⁻¹
  have hJ : 0<J := hq.trans hqJ
  have hq2 : 0<q^2 := by positivity
  have hJ2 : 0<J^2 := by positivity
  have hdiff : 0<J^2-q^2 := by nlinarith [mul_pos (sub_pos.mpr hqJ) (add_pos hJ hq)]
  have hA : 0<(J^2)⁻¹ := inv_pos.mpr hJ2
  have hAB : (J^2)⁻¹<(q^2)⁻¹ := (inv_lt_inv₀ hJ2 hq2).mpr (sub_pos.mp hdiff)
  have hS' : ∀ i∈S,(q^2)⁻¹≤x i := by
    intro i hi
    exact (inv_le_inv₀ hq2 (pow_pos (hj i) 2)).mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr (hS i hi)) (add_nonneg hq.le (hj i).le)])
  have hI' : ∀ i∉S,(J^2)⁻¹≤x i ∧ x i≤(q^2)⁻¹ := by
    intro i hi
    refine ⟨(inv_le_inv₀ hJ2 (pow_pos (hj i) 2)).mpr ?_,
      (inv_le_inv₀ (pow_pos (hj i) 2) hq2).mpr ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hI i hi).2) (add_nonneg hJ.le (hj i).le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hI i hi).1) (add_nonneg hq.le (hj i).le)]
  have hh := tail_interval m d hm x w S hd _ _ hA hAB hS' hI' hw
  have hs := mul_le_mul_of_nonneg_right hh (mul_nonneg hJ2.le hq2.le)
  have he1 : 2*(d:K)^2*(J^2)⁻¹*(J^2*q^2)=2*(d:K)^2*q^2 := by
    field_simp <;> ring
  have he2 : ((q^2)⁻¹-(J^2)⁻¹)*((∑ i,|w i|)-1)*(J^2*q^2)
      = (J^2-q^2)*((∑ i,|w i|)-1) := by
    field_simp <;> ring
  rw [he1,he2] at hs
  have h0 : ∑ i,w i=1 := by simpa using hw 0 hm
  have hg := ExtrapolationCancellationDual.merge_gap w alpha (1/4) h0 hAlpha
  have hg' : (3/4:K)*((∑ i,|w i|)-1) ≤
      ((∑ i,(1-alpha i)*|w i|)+|∑ i,alpha i*w i|)-1 := by linarith
  have hleft := mul_le_mul_of_nonneg_left hs (by norm_num : (0:K)≤3/4)
  have hright := mul_le_mul_of_nonneg_left hg' hdiff.le
  nlinarith only [hleft,hright]

end RKResearch.Certified.ExtrapolationChebyshev
