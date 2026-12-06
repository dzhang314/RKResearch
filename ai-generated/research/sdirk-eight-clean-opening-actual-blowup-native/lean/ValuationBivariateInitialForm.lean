module

public import RKCert.ReviewedNative.ValuationBivariateWeightedCenter
import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-! After the centered ratio is integral, substitute Y=wX
without a denominator. Exact lower mixed zeros then force the
residual first homogeneous form to vanish. This remains valid in
an arbitrary valuation subring. -/
namespace RKResearch.Certified.ValuationBivariateWeightedCenter
open Polynomial
open scoped BigOperators

section Read
variable {R : Type*} [CommRing R]

noncomputable def blowupPolynomial (P : (R[X])[X]) (w : R) : R[X] :=
  (P.map (compRingHom (C w*X))).eval X

theorem blowup_coeff (P : (R[X])[X]) (w : R) (N n : ℕ)
    (cap : P.natDegree<N) :
    (blowupPolynomial P w).coeff n=
      ∑i∈Finset.range N,if i≤n then ((P.coeff i).coeff (n-i))*w^(n-i) else 0 := by
  let F : R[X]→+*R[X]:=compRingHom (C w*X)
  have cap' : (P.map F).natDegree<N :=
    lt_of_le_of_lt (Polynomial.natDegree_map_le (p:=P) (f:=F)) cap
  have read:=radial_coeff (P.map F) (1:R) N n cap'
  have e : (C (1:R)*X:R[X])=X := by simp
  rw [e] at read
  change ((P.map F).eval X).coeff n=_
  rw [read]
  simp only [Polynomial.coeff_map,F,Polynomial.coe_compRingHom_apply,
    Polynomial.comp_C_mul_X_coeff,one_pow,mul_one]

theorem blowup_eval (P : (R[X])[X]) (w x : R) :
    (blowupPolynomial P w).eval x=(P.eval (C x)).eval (w*x) := by
  let E : R[X]→+*R:=evalRingHom x
  let F : R[X]→+*R[X]:=compRingHom (C w*X)
  let G : R[X]→+*R:=evalRingHom (w*x)
  have mapcomp : E.comp F=G := by
    apply RingHom.ext
    intro p
    change (p.comp (C w*X)).eval x=p.eval (w*x)
    rw [eval_comp,eval_mul,eval_C,eval_X]
  have ex : E (X:R[X])=x := by simp [E]
  have cx : G (C x)=x := by simp [G]
  have l:=Polynomial.eval_map_apply E (p:=P.map F) (X:R[X])
  rw [ex,Polynomial.map_map,mapcomp] at l
  have r:=Polynomial.eval_map_apply G (p:=P) (C x)
  rw [cx] at r
  exact l.symm.trans r

end Read

variable {K : Type*} [Field K]

/-- Factor the common symbolic X^m from P(X,wX), then cancel
only the nonzero actual reciprocal-diagonal coordinate. Its
residue-zero condition gives a scalar equation in the residue of w. -/
theorem blowup_initial_residue_zero (T : ValuationSubring K)
    (P : (T[X])[X]) (x y w : T) (m : ℕ)
    (nx : x≠0) (small : IsLocalRing.residue T x=0)
    (factor : y=w*x)
    (lower : ∀i j : ℕ,i+j<m→((P.coeff i).coeff j)=0)
    (root : (P.eval (C x)).eval y=0) :
    (∑i∈Finset.range (m+1),
      IsLocalRing.residue T ((P.coeff i).coeff (m-i))*
        (IsLocalRing.residue T w)^(m-i))=0 := by
  classical
  let Q:=blowupPolynomial P w
  let N:=max (P.natDegree+1) (m+1)
  have cap : P.natDegree<N :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have enough : m+1≤N := le_max_right _ _
  have read (n : ℕ) : Q.coeff n=
      ∑i∈Finset.range N,if i≤n then ((P.coeff i).coeff (n-i))*w^(n-i) else 0 :=
    blowup_coeff P w N n cap
  have qroot : Q.eval x=0 := by
    change (blowupPolynomial P w).eval x=0
    rw [blowup_eval,←factor]
    exact root
  have lower_coeff (n : ℕ) (hn : n<m) : Q.coeff n=0 := by
    rw [read n]
    apply Finset.sum_eq_zero
    intro i _
    by_cases le : i≤n
    · have vanish:=lower i (n-i) (by omega)
      rw [ite_eq_left le,vanish,zero_mul]
    · rw [ite_eq_right le]
  have divisible : (X:T[X])^m∣Q := Polynomial.X_pow_dvd_iff.mpr lower_coeff
  obtain ⟨A,hA⟩:=divisible
  have a0 : Q.coeff m=A.coeff 0 := by
    rw [hA]
    simpa only [zero_add] using (coeff_X_pow_mul A m 0)
  rw [hA,eval_mul,eval_pow,eval_X] at qroot
  have aroot : A.eval x=0 :=
    (mul_eq_zero.mp qroot).resolve_left (pow_ne_zero m nx)
  let ρ:=IsLocalRing.residue T
  have e : (A.map ρ).eval (ρ x)=ρ (A.eval x) :=
    Polynomial.eval_map_apply ρ (p:=A) x
  have xs : ρ x=0 := small
  have reduced : ρ (Q.coeff m)=0 := by
    calc
      _=ρ (A.coeff 0) := congrArg ρ a0
      _=(A.map ρ).coeff 0 := (Polynomial.coeff_map (p:=A) ρ 0).symm
      _=(A.map ρ).eval 0 := coeff_zero_eq_eval_zero _
      _=(A.map ρ).eval (ρ x) := by rw [xs]
      _=ρ (A.eval x) := e
      _=0 := by rw [aroot,map_zero]
  rw [read m,map_sum] at reduced
  have sum :
      (∑i∈Finset.range N,ρ (if i≤m then ((P.coeff i).coeff (m-i))*w^(m-i) else 0))=
        ∑i∈Finset.range (m+1),ρ ((P.coeff i).coeff (m-i))*(ρ w)^(m-i) := by
    calc
      _=(∑i∈Finset.range (m+1),ρ (if i≤m then ((P.coeff i).coeff (m-i))*w^(m-i) else 0)) := by
        symm
        apply Finset.sum_subset (Finset.range_mono enough)
        intro i _ absent
        have outside : ¬i≤m := by
          intro le
          exact absent (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
        rw [ite_eq_right outside,map_zero]
      _=_ := by
        apply Finset.sum_congr rfl
        intro i hi
        have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [ite_eq_left le,map_mul,map_pow]
  rw [sum] at reduced
  exact reduced

end RKResearch.Certified.ValuationBivariateWeightedCenter
