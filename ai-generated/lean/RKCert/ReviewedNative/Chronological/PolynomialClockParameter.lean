module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Two polynomial clock coefficients determine the monic parameter -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial

variable {K : Type*} [Field K]

private theorem coeff_taylor_one_below_lead (p : K[X]) (pos : 0<p.natDegree) :
    (taylor 1 p).coeff (p.natDegree-1)=p.coeff (p.natDegree-1)+(p.natDegree:K)*p.leadingCoeff := by
  let f := p.eraseLead
  let n := p.natDegree
  let j := n-1
  have hn : j+1=n := Nat.sub_add_cancel pos
  have jn : j<n := by omega
  have bound : f.natDegree≤j := eraseLead_natDegree_le p
  have rem : (taylor 1 f).coeff j=p.coeff j := by
    have orig : f.coeff j=p.coeff j := eraseLead_coeff_of_ne _ jn.ne
    by_cases eq : f.natDegree=j
    · rw [← eq,coeff_taylor_natDegree,← coeff_natDegree,eq,orig]
    · have lt := lt_of_le_of_ne bound eq
      rw [coeff_eq_zero_of_natDegree_lt (show (taylor 1 f).natDegree<j by simpa using lt),
        ← orig,coeff_eq_zero_of_natDegree_lt lt]
  have expansion : taylor 1 p=taylor 1 f+C p.leadingCoeff*(X+1)^n := by
    have mono : taylor (1:K) (C p.leadingCoeff*X^n)=C p.leadingCoeff*(X+1)^n := by
      rw [C_mul_X_pow_eq_monomial,taylor_monomial,map_one]
    rw [← mono,← map_add]
    exact congrArg (taylor (1:K)) (eraseLead_add_C_mul_X_pow p).symm
  have choose : n.choose j=n := by
    simpa only [hn] using Nat.choose_succ_self_right j
  change (taylor 1 p).coeff j=p.coeff j+(n:K)*p.leadingCoeff
  rw [expansion,coeff_add,rem,coeff_C_mul,coeff_X_add_one_pow,choose,mul_comm p.leadingCoeff (n:K)]

/-- For a genuine positive-degree polynomial, if the cleared
clock error loses the top two powers then its clock is the scalar
numerator coefficient and its monic denominator shift is exactly
the polynomial degree in the base field. No characteristic-zero
or division by the degree is used. -/
theorem polynomial_clock_shift_of_two_lost_coeffs
    (p : K[X]) (pos : 0<p.natDegree) (y μ ε : K) (μ₀ : μ≠0) :
    let e := C y*(X*p)+C (y*ε)*p-C μ*(X*taylor 1 p)
    e.natDegree<p.natDegree → y=μ ∧ ε=(p.natDegree:K) := by
  intro e small
  let n := p.natDegree
  have lc : p.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (by
    intro z
    simp [z] at pos)
  have top := coeff_eq_zero_of_natDegree_lt (small.trans (Nat.lt_succ_self n))
  change e.coeff (n+1)=0 at top
  have far : p.coeff (n+1)=0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self n)
  simp only [e,coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul,far,mul_zero,add_zero,
    show p.coeff n=p.leadingCoeff from coeff_natDegree,show (taylor 1 p).coeff n=p.leadingCoeff from coeff_taylor_natDegree 1 p] at top
  have same : y=μ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right lc
    rw [sub_mul]
    exact top
  have step (q : K[X]) : (X*q).coeff n=q.coeff (n-1) := by
    exact (congrArg (fun k => (X*q).coeff k) (Nat.sub_add_cancel pos).symm).trans (coeff_X_mul q _)
  have second := coeff_eq_zero_of_natDegree_lt small
  change e.coeff n=0 at second
  simp only [e,coeff_sub,coeff_add,coeff_C_mul,step,show p.coeff n=p.leadingCoeff from coeff_natDegree] at second
  have lower : (taylor (1:K) p).coeff (n-1)=p.coeff (n-1)+(n:K)*p.leadingCoeff :=
    coeff_taylor_one_below_lead p pos
  rw [lower] at second
  have e0 : (ε-(n:K))*(μ*p.leadingCoeff)=0 := by
    rw [same] at second
    calc
      _ = μ*p.coeff (n-1)+μ*ε*p.leadingCoeff-
          μ*(p.coeff (n-1)+(n:K)*p.leadingCoeff) := by ring
      _ = 0 := second
  exact ⟨same,sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right (mul_ne_zero μ₀ lc))⟩

/-- A polynomial error in a constant kernel cannot have a
coefficient hidden from its detecting physical head. This bounds
the entire polynomial error without a rational-lift calculation. -/
theorem polynomial_read_kernel_degree_cap
    {I J κ : Type*} [Fintype I] (Q : Matrix κ I K) (head : J → I)
    (visible : ∀ v∈Q.mulVecLin.ker, (∀ i, v (head i)=0) → v=0)
    (p : I → K[X]) (zero : (Q.map C).mulVecLin p=0) (m : ℕ)
    (cap : ∀ i, (p (head i)).natDegree≤m) :
    ∀ j, (p j).natDegree≤m := by
  classical
  intro j
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  let v := fun i => (p i).coeff n
  have ker : v∈Q.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext k
    have e := congrArg (fun y : κ → K[X] => (y k).coeff n) zero
    change (∑ i, C (Q k i)*p i).coeff n=0 at e
    change (∑ i, Q k i*(p i).coeff n)=0
    simpa only [finsetSum_coeff,coeff_C_mul] using e
  exact congrFun (visible v ker (fun i => coeff_eq_zero_of_natDegree_lt ((cap i).trans_lt hn))) j

/-- A cleared clock relation whose nonzero numerator divides X and
whose denominator is monic has the exact scalar parameter forced by
an attained positive proper degree. A constant numerator is
excluded by the two lost coefficients and the paid degree cast. -/
theorem polynomial_clock_parameter_of_numerator_dvd_X
    (p a b : K[X]) (y : K) (proper : y≠0)
    (aMonic : a.Monic) (bNZ : b≠0) (divides : b∣(X : K[X]))
    (large : 2≤p.natDegree) (degreeNZ : (p.natDegree:K)≠0) :
    let e := a*C y*p-b*taylor 1 p
    e.natDegree+2≤max a.natDegree b.natDegree+p.natDegree →
    a=X+C (p.natDegree:K) ∧ b=C y*X := by
  intro e cap
  let n := p.natDegree
  have aNZ : a≠0 := aMonic.ne_zero
  have pNZ : p≠0 := by intro z; rw [z,natDegree_zero] at large; omega
  have tNZ : taylor 1 p≠0 := by
    intro zero
    have d := natDegree_taylor p (1:K)
    rw [zero,natDegree_zero] at d
    omega
  have leftDegree : (a*C y*p).natDegree=a.natDegree+n := by
    rw [natDegree_mul (mul_ne_zero aNZ (C_ne_zero.mpr proper)) pNZ,
      natDegree_mul aNZ (C_ne_zero.mpr proper),natDegree_C,add_zero]
  have rightDegree : (b*taylor 1 p).natDegree=b.natDegree+n := by
    rw [natDegree_mul bNZ tNZ,natDegree_taylor]
  have equal : a.natDegree=b.natDegree := by
    by_contra neq
    rcases lt_or_gt_of_ne neq with lt|gt
    · have dist : (a*C y*p).natDegree < (b*taylor 1 p).natDegree := by
        rw [leftDegree,rightDegree]
        exact Nat.add_lt_add_right lt n
      have eDeg : e.natDegree=b.natDegree+n :=
        (natDegree_sub_eq_right_of_natDegree_lt dist).trans rightDegree
      rw [eDeg,max_eq_right lt.le] at cap
      omega
    · have dist : (b*taylor 1 p).natDegree < (a*C y*p).natDegree := by
        rw [leftDegree,rightDegree]
        exact Nat.add_lt_add_right gt n
      have eDeg : e.natDegree=a.natDegree+n :=
        (natDegree_sub_eq_left_of_natDegree_lt dist).trans leftDegree
      rw [eDeg,max_eq_left gt.le] at cap
      omega
  have bSmall : b.natDegree≤1 := (natDegree_le_of_dvd divides X_ne_zero).trans_eq natDegree_X
  have bOne : b.natDegree=1 := by
    by_contra notOne
    have bZero : b.natDegree=0 := by omega
    have aZero : a.natDegree=0 := equal.trans bZero
    have aOne : a=1 := (aMonic.natDegree_eq_zero).mp aZero
    let μ := b.coeff 0
    have bConst : b=C μ := eq_C_of_natDegree_eq_zero bZero
    have muNZ : μ≠0 := fun zero => bNZ (bConst.trans (by rw [zero,map_zero]))
    have eSmall : e.natDegree+2≤n := by rw [aZero,bZero,max_self,zero_add] at cap; exact cap
    have exactError : C y*(X*p)+C (y*(0:K))*p-C μ*(X*taylor 1 p)=X*e := by
      simp only [e,aOne,bConst,one_mul,mul_zero,map_zero,zero_mul,add_zero]
      ring
    have less : (C y*(X*p)+C (y*(0:K))*p-C μ*(X*taylor 1 p)).natDegree<n := by
      rw [exactError]
      have eq := natDegree_mul_le (p := (X : K[X])) (q := e)
      rw [natDegree_X] at eq
      omega
    exact degreeNZ ((polynomial_clock_shift_of_two_lost_coeffs p (by omega : 0<n) y μ 0 muNZ less).2.symm)
  have aOne : a.natDegree=1 := equal.trans bOne
  let ε := a.coeff 0
  let μ := b.coeff 1
  have aForm : a=X+C ε := aMonic.eq_X_add_C aOne
  have μNZ : μ≠0 := by
    change b.coeff 1≠0
    rw [← bOne,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr bNZ
  obtain ⟨w,hw⟩ := divides
  have wNZ : w≠0 := by
    intro z
    rw [z,mul_zero] at hw
    exact X_ne_zero hw
  have wDeg : w.natDegree=0 := by
    have h := natDegree_mul bNZ wNZ
    rw [← hw,natDegree_X,bOne] at h
    omega
  have wForm : w=C (w.coeff 0) := eq_C_of_natDegree_eq_zero wDeg
  have wConst : w.coeff 0≠0 := fun zero => wNZ (wForm.trans (by rw [zero,map_zero]))
  have bConst : b.coeff 0=0 := by
    have v := congrArg (fun p : K[X] => p.eval 0) hw
    rw [eval_X,eval_mul,wForm,eval_C] at v
    rw [coeff_zero_eq_eval_zero]
    exact (mul_eq_zero.mp v.symm).resolve_right wConst
  have bForm : b=C μ*X := by simpa only [bConst,map_zero,add_zero] using eq_X_add_C_of_natDegree_le_one bSmall
  have exactError : C y*(X*p)+C (y*ε)*p-C μ*(X*taylor 1 p)=e := by
    simp only [e,aForm,bForm,map_mul]
    ring
  have less : (C y*(X*p)+C (y*ε)*p-C μ*(X*taylor 1 p)).natDegree<n := by
    rw [exactError]
    rw [aOne,bOne,max_self] at cap
    omega
  obtain ⟨hy,he⟩ := polynomial_clock_shift_of_two_lost_coeffs p (by omega : 0<n) y μ ε μNZ less
  exact ⟨aForm.trans (by rw [he]),bForm.trans (by rw [hy])⟩

end RKResearch.Certified.Graded.Chronological
