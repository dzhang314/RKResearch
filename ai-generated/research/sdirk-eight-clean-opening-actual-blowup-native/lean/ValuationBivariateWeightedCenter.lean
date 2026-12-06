module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

/-! A polynomial center ratio, directly in the outer-diagonal
coefficient orientation. First derive the exact radial-substitution
coefficient formula over a commutative ring. Then lower mixed
coefficient vanishing and a unit pure-inner coefficient force the
centered opening/diagonal ratio into any valuation subring. -/
namespace RKResearch.Certified.ValuationBivariateWeightedCenter
open Polynomial
open scoped BigOperators

section Read
variable {R : Type*} [CommRing R]

/-- In P(aY,Y), the coefficient at degree n is the sum along the
original mixed antidiagonal, with the outer coefficient weighted
by a^i. The arbitrary finite cap N has to cover the outer degree. -/
theorem radial_coeff (P : (R[X])[X]) (a : R) (N n : ℕ)
    (cap : P.natDegree<N) :
    (P.eval (C a*X)).coeff n=
      ∑i∈Finset.range N,if i≤n then ((P.coeff i).coeff (n-i))*a^i else 0 := by
  have e:=congrArg (fun p : (R[X])[X]=>p.eval (C a*X))
    (P.as_sum_range_C_mul_X_pow' cap)
  have read : P.eval (C a*X)=∑i∈Finset.range N,P.coeff i*(C a*X)^i := by
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using e
  rw [read,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,←C_pow,←mul_assoc,coeff_mul_X_pow']
  by_cases le : i≤n
  · simp only [ite_eq_left le,coeff_mul_C]
  · simp only [ite_eq_right le]

end Read

variable {K : Type*} [Field K]

/-- If the actual centered polynomial has no mixed terms below
total degree m, its pure-inner degree-m coefficient has nonzero
residue, and it vanishes at a point with nonzero small y, then
y/x is integral. No completeness, discrete valuation, normalized
value group or inverse of the outer coordinate is assumed. -/
theorem ratio_mem_of_bivariate_center (T : ValuationSubring K)
    (P : (T[X])[X]) (x y : T) (m : ℕ)
    (y_nonzero : y≠0) (y_small : IsLocalRing.residue T y=0)
    (lower : ∀i j : ℕ,i+j<m→((P.coeff i).coeff j)=0)
    (pure_top : IsLocalRing.residue T ((P.coeff 0).coeff m)≠0)
    (root : (P.eval (C x)).eval y=0) :
    (y:K)/(x:K)∈T := by
  classical
  by_contra hn
  have ny : (y:K)≠0 := by
    intro z
    exact y_nonzero (Subtype.ext z)
  have small : ((y:K)/(x:K))⁻¹∈T.nonunits :=
    T.inv_mem_nonunits_iff.mpr (Or.inr hn)
  obtain ⟨rm,rs⟩ :=
    (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A:=T)).mp small
  let r : T:=⟨((y:K)/(x:K))⁻¹,rm⟩
  have r_small : IsLocalRing.residue T r=0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 rs
  have xeq : x=r*y := by
    apply Subtype.ext
    change (x:K)=((y:K)/(x:K))⁻¹*(y:K)
    rw [inv_div,div_mul_cancel₀ _ ny]
  let Q : T[X]:=P.eval (C r*X)
  let F : T[X]→+*T:=evalRingHom y
  have fr : F (C r*X)=r*y := by simp [F]
  have fx : F (C x)=x := by simp [F]
  have eval_r : (P.map F).eval (r*y)=Q.eval y := by
    have e:=Polynomial.eval_map_apply F (p:=P) (C r*X)
    rw [fr] at e
    exact e
  have eval_x : (P.map F).eval x=0 := by
    have e:=Polynomial.eval_map_apply F (p:=P) (C x)
    rw [fx] at e
    change (P.map F).eval x=(P.eval (C x)).eval y at e
    rw [root] at e
    exact e
  have qroot : Q.eval y=0 := by
    rw [←eval_r,←xeq]
    exact eval_x
  let N:=P.natDegree+1
  have cap : P.natDegree<N := Nat.lt_succ_self _
  have read (n : ℕ) : Q.coeff n=
      ∑i∈Finset.range N,if i≤n then ((P.coeff i).coeff (n-i))*r^i else 0 :=
    radial_coeff P r N n cap
  have small_coeff (n : ℕ) (hn : n<m) : Q.coeff n=0 := by
    rw [read n]
    apply Finset.sum_eq_zero
    intro i _
    by_cases le : i≤n
    · have vanish:=lower i (n-i) (by omega)
      rw [ite_eq_left le,vanish,zero_mul]
    · rw [ite_eq_right le]
  let ρ:=IsLocalRing.residue T
  have rz : ρ r=0 := r_small
  have pure : ρ (Q.coeff m)=ρ ((P.coeff 0).coeff m) := by
    rw [read m,map_sum,Finset.sum_eq_single 0]
    · simp
    · intro i _ ne
      by_cases le : i≤m
      · rw [ite_eq_left le,map_mul,map_pow,rz,zero_pow ne,mul_zero]
      · rw [ite_eq_right le,map_zero]
    · intro absent
      have live : (0:ℕ)∈Finset.range N := Finset.mem_range.mpr (Nat.zero_lt_succ _)
      exact (absent live).elim
  have divisible : (X:T[X])^m∣Q := Polynomial.X_pow_dvd_iff.mpr small_coeff
  obtain ⟨A,hA⟩:=divisible
  have a0 : Q.coeff m=A.coeff 0 := by
    rw [hA]
    simpa only [zero_add] using (coeff_X_pow_mul A m 0)
  rw [hA,eval_mul,eval_pow,eval_X] at qroot
  have aroot : A.eval y=0 :=
    (mul_eq_zero.mp qroot).resolve_left (pow_ne_zero m y_nonzero)
  have e : (A.map ρ).eval (ρ y)=ρ (A.eval y) :=
    Polynomial.eval_map_apply ρ (p:=A) y
  have yz : ρ y=0 := y_small
  have reduced : ρ (A.coeff 0)=0 := by
    calc
      _=(A.map ρ).coeff 0 := (Polynomial.coeff_map (p:=A) ρ 0).symm
      _=(A.map ρ).eval 0 := coeff_zero_eq_eval_zero _
      _=(A.map ρ).eval (ρ y) := by rw [yz]
      _=ρ (A.eval y) := e
      _=0 := by rw [aroot,map_zero]
  apply pure_top
  change ρ ((P.coeff 0).coeff m)=0
  rw [←pure,a0]
  exact reduced

end RKResearch.Certified.ValuationBivariateWeightedCenter
