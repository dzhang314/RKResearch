module
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.CentralDifference
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def delta (g : K[X]) : K[X] := g.comp (X+1) - g.comp (X-1)

omit [CharZero K] in
theorem delta_add (f g : K[X]) : delta (f+g)=delta f+delta g := by
  simp [delta, add_comp]
  abel

omit [CharZero K] in
theorem delta_C_mul (a : K) (g : K[X]) : delta (C a*g)=C a*delta g := by
  simp [delta, mul_comp, mul_sub]

omit [CharZero K] in
theorem delta_pow_coeff (n i : ℕ) :
    (delta ((X:K[X])^n)).coeff i =
      (n.choose i:K)*(1-(-1:K)^(n-i)) := by
  simp only [delta, pow_comp, X_comp, coeff_sub]
  rw [← C_1, show (X:K[X])-C 1=X+C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow, coeff_X_add_C_pow]
  simp
  ring

theorem delta_pow_degree (n : ℕ) : (delta ((X:K[X])^(n+1))).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [delta_pow_coeff]
  have he : n+1-i=0 := by omega
  simp [he]

theorem delta_pow_top (n : ℕ) :
    (delta ((X:K[X])^(n+1))).coeff n = 2*(n+1:K) := by
  rw [delta_pow_coeff]
  simp [Nat.choose_succ_self_right]
  ring

/-- The centered finite difference is surjective with a one-degree
polynomial lift. The leading coefficient is prescribed. -/
theorem lift (n : ℕ) (f : K[X]) (hf : f.natDegree ≤ n) :
    ∃ g : K[X], g.natDegree ≤ n+1 ∧ delta g = f ∧
      g.coeff (n+1) = f.coeff n / (2*(n+1:K)) := by
  induction n generalizing f with
  | zero =>
    refine ⟨C (f.coeff 0/2)*X, ?_, ?_, ?_⟩
    · exact (natDegree_mul_le.trans (by simp))
    · rw [delta_C_mul]
      have he : delta (X:K[X])=C 2 := by simp [delta, map_ofNat]; ring
      rw [he, ← C_mul]
      simpa using (eq_C_of_natDegree_le_zero hf).symm
    · simp
  | succ n ih =>
    let a := f.coeff (n+1)/(2*(n+1+1:K))
    let q : K[X] := C a*X^(n+1+1)
    have hd : (delta q).natDegree ≤ n+1 := by
      rw [show delta q = C a * delta ((X:K[X])^(n+1+1)) by exact delta_C_mul _ _]
      exact (natDegree_C_mul_le _ _).trans (delta_pow_degree (K:=K) (n+1))
    have hc : (delta q).coeff (n+1) = f.coeff (n+1) := by
      simp only [q, delta_C_mul, coeff_C_mul, delta_pow_top, a]
      push_cast
      have hn : (n:K)+1+1 ≠ 0 := by exact_mod_cast (show n+1+1 ≠ 0 by omega)
      field_simp [hn]
    have hr : (f-delta q).natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with he|he
      · subst i
        simp [hc]
      · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hf.trans_lt he),
          coeff_eq_zero_of_natDegree_lt (hd.trans_lt he), sub_self]
    obtain ⟨g,hg,he,_⟩ := ih (f-delta q) hr
    refine ⟨q+g, ?_, ?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) (by omega))
    · rw [delta_add,he]; abel
    · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n+1+1)]
      simp [q, a, Nat.cast_add]

omit [CharZero K] in
theorem delta_reflect (g : K[X]) :
    delta (g.comp (-X)) = -(delta g).comp (-X) := by
  simp only [delta, sub_comp, comp_assoc, neg_comp, X_comp, add_comp, one_comp]
  have he : -(X+1:K[X]) = (-X)-1 := by ring
  have ho : -(X-1:K[X]) = -X+1 := by ring
  rw [he,ho]
  simp

/-- Symmetrization chooses the parity-preserving lift directly, rather
than proving it by uniqueness of a primitive. -/
theorem parity_lift (n : ℕ) (f : K[X]) (hf : f.natDegree ≤ n)
    (hp : f.comp (-X) = C ((-1:K)^n)*f) :
    ∃ g : K[X], g.natDegree ≤ n+1 ∧ delta g=f ∧
      g.comp (-X)=C ((-1:K)^(n+1))*g ∧
      g.coeff (n+1)=f.coeff n/(2*(n+1:K)) := by
  obtain ⟨u,hu,hd,ht⟩ := lift n f hf
  let a : K := (-1)^(n+1)
  have ha : a*a=1 := by dsimp [a]; rw [← mul_pow]; simp
  have hb : -a*(-1:K)^n=1 := by
    dsimp [a]; rw [pow_succ]; ring_nf
    rw [mul_comm n 2, pow_mul]; simp
  let g := C (2⁻¹:K)*(u+C a*u.comp (-X))
  have hu' : (u.comp (-X)).natDegree ≤ n+1 := by
    exact natDegree_comp_le.trans (by simpa using hu)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_add_le _ _).trans (max_le hu ((natDegree_C_mul_le _ _).trans hu'))
  · simp only [g,delta_C_mul,delta_add,delta_reflect,hd,hp]
    have htwo : (2:K) ≠ 0 := by norm_num
    have hcoef : C a * -(C ((-1:K)^n)*f)=f := by
      calc
        _ = C (-a*(-1:K)^n)*f := by simp [map_mul, map_neg]; ring
        _ = f := by simp [hb]
    rw [hcoef, ← two_mul, ← C_ofNat, ← mul_assoc, ← C_mul, inv_mul_cancel₀ htwo, C_1, one_mul]
  · simp only [g,mul_comp,add_comp,C_comp,comp_assoc,neg_comp,X_comp,neg_neg,comp_X]
    have hh : C a * C a = (1:K[X]) := by rw [← C_mul, ha, C_1]
    calc
      _ = C (2⁻¹:K)*(u.comp (-X)+C a*u) := rfl
      _ = C a*(C (2⁻¹:K)*(u+C a*u.comp (-X))) := by
        rw [mul_left_comm (C a)]
        have he : C a*(u+C a*u.comp (-X))=C a*u+u.comp (-X) := by rw [mul_add, ← mul_assoc, hh, one_mul]
        rw [he]
        ring
  · have hr : (u.comp (-X)).coeff (n+1) = a*u.coeff (n+1) := by
      rw [show (-X:K[X])=C (-1)*X by simp, comp_C_mul_X_coeff]
      ring
    simp only [g, coeff_C_mul, coeff_add, hr]
    rw [← mul_assoc,ha,one_mul,← two_mul,← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:K)≠0),one_mul,ht]


omit [CharZero K] in
theorem parity_eval (n : ℕ) (g : K[X])
    (h : g.comp (-X)=C ((-1:K)^n)*g) (x : K) :
    g.eval (-x)=(-1:K)^n*g.eval x := by
  have he := congrArg (eval x) h
  simpa [eval_comp] using he

/-- The midpoint recurrence uses half of the centered difference at the
odd anchor and zero at the even anchor. A single polynomial lemma
supplies both choices, with the same top coefficient. -/
theorem anchored_lift (n : ℕ) (f : K[X]) (hf : f.natDegree ≤ n)
    (hp : f.comp (-X)=C ((-1:K)^n)*f) (i : Bool)
    (hz : (-1:K)^(n+1)=1 → f.eval 0=0) :
    ∃ g : K[X], g.natDegree ≤ n+1 ∧ delta g=f ∧
      g.comp (-X)=C ((-1:K)^(n+1))*g ∧
      g.coeff (n+1)=f.coeff n/(2*(n+1:K)) ∧
      (if i then g.eval 1=f.eval 0/2 else g.eval 0=0) := by
  obtain ⟨u,hu,hd,hpar,ht⟩ := parity_lift n f hf hp
  have hs : (-1:K)^(n+1)=1 ∨ (-1:K)^(n+1)=-1 := by
    have h : ((-1:K)^(n+1))^2=1 := by rw [← pow_mul,mul_comm (n+1) 2,pow_mul]; simp
    exact sq_eq_one_iff.mp h
  rcases hs with hs|hs
  · let a := if i then u.eval 1 else u.eval 0
    let g := u-C a
    refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le hu (by simp))
    · simp [g,delta,sub_comp] at ⊢ hd
      rw [← hd]
    · simp [g,sub_comp,hpar,hs]
    · simp [g,ht]
    · cases i <;> simp [g,a,hz hs]
  · refine ⟨u,hu,hd,hpar,ht,?_⟩
    cases i
    · have he := parity_eval (n+1) u hpar (0:K)
      rw [hs] at he
      simp at he
      simp only [Bool.false_eq_true, ite_false]; linear_combination he/2
    · have he := parity_eval (n+1) u hpar (1:K)
      rw [hs] at he
      have hh := congrArg (eval 0) hd
      simp [delta,eval_comp] at hh
      simp at he ⊢
      linear_combination (hh+he)/2

end RKResearch.Certified.CentralDifference
