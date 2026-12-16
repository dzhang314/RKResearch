module

public import RKCert.ReviewedNative.Chronological.RationalScalarRowContinuation
public import RKCert.ReviewedNative.Chronological.PolynomialClockParameter
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The sampled cleared scalar row identity -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial

variable {K : Type*} [Field K]

/-- The exact and sampled scalar continuation share the same affine
divisibility. At least `q+3` distinct paid edges force a polynomial
row of degree at most `q` and determine both actual endpoints.
For a clock/diagonal zero row the predecessor equation is used to
determine the first endpoint instead of dividing by that row. -/
theorem sampled_scalar_polynomial_row
    (S : Finset K) (q : ℕ) (enough : q+3≤S.card)
    (y a μ : K) (μ₀ : μ≠0) (E Q : K[X])
    (lowE : E.natDegree+2≤q) (lowQ : Q.natDegree≤q)
    (u v : K → K)
    (paid : ∀ n∈S, n≠0 ∧ n+(q:K)≠0 ∧ n-1≠0) :
    let A := C y-C a*X
    let N := X*Q-E
    (∀ n∈S, A.eval n*u n=N.eval n ∧ A.eval (n+1)*v n=N.eval (n+1) ∧
      μ*n*v n=(n+(q:K))*(y*u n+E.eval n)) →
    (y=0 → a=0 → ∀ n∈S, μ*(n-1)*u n=(n-1+(q:K))*E.eval (n-1)) →
    ∃ p : K[X], p.natDegree≤q ∧ ∀ n∈S, p.eval n=u n ∧ p.eval (n+1)=v n := by
  classical
  intro A N samples predecessor
  let M := X+C (q:K)
  let σ (p : K[X]) := p.comp (X+1)
  have shiftEval (p : K[X]) (n : K) : (σ p).eval n=p.eval (n+1) := by
    change ((p.comp (X+1))).eval n=p.eval (n+1)
    rw [eval_comp,eval_add,eval_X,eval_one]
  have eA (n : K) : A.eval n=y-a*n := by simp only [A,eval_sub,eval_mul,eval_C,eval_X]
  have eM (n : K) : M.eval n=n+(q:K) := by simp only [M,eval_add,eval_X,eval_C]
  have eN (n : K) : N.eval n=n*Q.eval n-E.eval n := by simp only [N,eval_sub,eval_mul,eval_X]
  have degM : M.natDegree=1 := natDegree_X_add_C _
  have degA : A.natDegree≤1 := (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)))
  have degN : N.natDegree≤q+1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    refine (natDegree_mul_le (p := X) (q := Q)).trans ?_
    rw [natDegree_X]
    omega
  have degσ (p : K[X]) : (σ p).natDegree=p.natDegree := by
    change ((p.comp (X+1))).natDegree=_
    rw [natDegree_comp,← C_1,natDegree_X_add_C,mul_one]
  have primitive (n : K) (hn : n∈S) : y*u n+E.eval n=n*(a*u n+Q.eval n) := by
    have p := (samples n hn).1
    rw [eA,eN] at p
    calc
      _ = (y-a*n)*u n+E.eval n+n*a*u n := by ring
      _ = _ := by rw [p]; ring
  have paidμ (n : K) (hn : n∈S) : μ*v n=(n+(q:K))*(a*u n+Q.eval n) := by
    have t := (samples n hn).2.2
    rw [primitive n hn] at t
    apply mul_left_cancel₀ (paid n hn).1
    calc
      _ = μ*n*v n := by ring
      _ = _ := by rw [t]; ring
  by_cases az : A=0
  · have y₀ : y=0 := by
      have eq := eA 0
      rw [az,eval_zero,mul_zero,sub_zero] at eq
      exact eq.symm
    have a₀ : a=0 := by
      have eq := eA 1
      rw [az,eval_zero,y₀,mul_one,zero_sub] at eq
      exact neg_eq_zero.mp eq.symm
    have n0 : N=0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' N S
      · intro n hn
        have e := (samples n hn).1
        rw [az,eval_zero,zero_mul] at e
        exact e.symm
      · omega
    have qe : X*Q=E := sub_eq_zero.mp n0
    have evQ (n : K) : E.eval n=n*Q.eval n := by
      rw [← qe,eval_mul,eval_X]
    let p := C μ⁻¹*((X+C (q:K)-1)*(Q.comp (X-1)))
    have pe (n : K) : p.eval n=μ⁻¹*((n+(q:K)-1)*Q.eval (n-1)) := by
      simp only [p,eval_mul,eval_C,eval_sub,eval_add,eval_X,eval_one,eval_comp]
    have pd : p.natDegree≤q := by
      by_cases q0 : Q=0
      · simp [p,q0]
      have e := congrArg natDegree qe
      rw [natDegree_mul X_ne_zero q0,natDegree_X] at e
      have pos : Q.natDegree+3≤q := by omega
      have bound : (X+C (q:K)-1:K[X]).natDegree≤1 := by
        refine (natDegree_sub_le _ _).trans (max_le (natDegree_X_add_C _).le ?_)
        simp
      have compl : (Q.comp (X-1)).natDegree=Q.natDegree := by
        rw [natDegree_comp,← C_1,natDegree_X_sub_C,mul_one]
      apply (natDegree_C_mul_le _ _).trans
      refine (natDegree_mul_le.trans (Nat.add_le_add bound compl.le)).trans ?_
      omega
    refine ⟨p,pd,?_⟩
    intro n hn
    have old := predecessor y₀ a₀ n hn
    rw [evQ] at old
    have key : μ*u n=(n-1+(q:K))*Q.eval (n-1) := by
      apply mul_left_cancel₀ (paid n hn).2.2
      calc
        _ = μ*(n-1)*u n := by ring
        _ = _ := by rw [old]; ring
    have next := paidμ n hn
    rw [a₀,zero_mul,zero_add] at next
    have one : μ⁻¹*μ=1 := inv_mul_cancel₀ μ₀
    constructor
    · rw [pe,show n+(q:K)-1=n-1+(q:K) by ring,← key,← mul_assoc,one,one_mul]
    · rw [pe,show n+1-1=n by ring,show n+1+(q:K)-1=n+(q:K) by ring,← next,← mul_assoc,one,one_mul]
  · let Root := C y*Q-C a*E
    have col : C a*N+Q*A=Root := by dsimp only [N,A,Root]; ring
    let Bad := C μ*σ N*A-M*Root*σ A
    have cleared : Bad=0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Bad S
      · intro n hn
        change (C μ*σ N*A-M*Root*σ A).eval n=0
        simp only [eval_sub,eval_mul,eval_C,shiftEval,eM]
        have p := (samples n hn).1
        have t := (samples n hn).2.1
        have evR : Root.eval n=a*N.eval n+Q.eval n*A.eval n := by
          rw [← col,eval_add,eval_mul,eval_mul,eval_C]
        rw [evR,sub_eq_zero,← p,← t]
        calc
          _ = (μ*v n)*(A.eval n*A.eval (n+1)) := by ring
          _ = _ := by rw [paidμ n hn]; ring
      · have droot : Root.natDegree≤q := by
          exact (natDegree_sub_le _ _).trans (max_le
            ((natDegree_C_mul_le _ _).trans lowQ) ((natDegree_C_mul_le _ _).trans (by omega)))
        have left : (C μ*σ N*A).natDegree≤q+2 := by
          have l : (C μ*σ N).natDegree≤q+1 := (natDegree_C_mul_le _ _).trans ((degσ N).le.trans degN)
          have b := natDegree_mul_le (p := C μ*σ N) (q := A)
          omega
        have right : (M*Root*σ A).natDegree≤q+2 := by
          have r := natDegree_mul_le (p := M) (q := Root)
          have b := natDegree_mul_le (p := M*Root) (q := σ A)
          have z := degσ A
          omega
        exact ((natDegree_sub_le _ _).trans (max_le left right)).trans_lt (by omega)
    have dA : A∣N := by
      by_cases a0 : a=0
      · have y0 : y≠0 := by intro yy; apply az; simp [A,a0,yy]
        have ev : A=C y := by simp [A,a0]
        refine ⟨C y⁻¹*N,?_⟩
        rw [ev,← mul_assoc,← map_mul,mul_inv_cancel₀ y0,map_one,one_mul]
      · have e := sub_eq_zero.mp (show C μ*σ N*A-M*Root*σ A=0 from cleared)
        have raw : C μ*((X*Q-C 1*E).comp (X+1))*(C y-C a*X)=
            (X+C (q:K))*(C y*Q-C (a*1)*E)*((C y-C a*X).comp (X+1)) := by
          simpa only [N,M,A,Root,σ,map_one,one_mul,mul_one] using e
        simpa only [A,N,map_one,one_mul] using scalar_affine_clearing_dvd E Q y a 1 μ (q:K) a0 μ₀ raw
    obtain ⟨p,ap⟩ := dA
    have sA : σ A≠0 := by
      change (taylor (1:K) A)≠0
      exact (taylor_eq_zero (1:K) A).not.mpr az
    have poly : C μ*σ p=M*(C a*p+Q) := by
      have e := sub_eq_zero.mp (show C μ*σ N*A-M*Root*σ A=0 from cleared)
      have mulσ : σ N=σ A*σ p := by
        change N.comp (X+1)=_
        rw [ap,mul_comp]
      have root : Root=A*(C a*p+Q) := by rw [← col,ap]; ring
      rw [mulσ,root] at e
      apply mul_left_cancel₀ (show A*σ A≠0 from mul_ne_zero az sA)
      calc
        _ = C μ*(σ A*σ p)*A := by ring
        _ = M*(A*(C a*p+Q))*σ A := e
        _ = _ := by ring
    have clock : C μ*(X*σ p)=M*(C y*p+E) := by
      have val : X*(C a*p+Q)=C y*p+E := by
        have e := ap
        change X*Q-E=(C y-C a*X)*p at e
        calc
          _ = (X*Q-E)-(C y-C a*X)*p+(C y*p+E) := by ring
          _ = _ := by rw [e,sub_self,zero_add]
      calc
        _ = X*(C μ*σ p) := by ring
        _ = _ := by rw [poly,← val]; ring
    have degree : p.natDegree≤q := by
      by_cases p₀ : p=0
      · simp [p₀]
      have dp := congrArg natDegree ap
      rw [natDegree_mul az p₀] at dp
      by_contra! too
      have eq : p.natDegree=q+1 := by omega
      have e : C y*(X*p)+C (y*(q:K))*p-C μ*(X*taylor 1 p)=-(M*E) := by
        change C y*(X*p)+C (y*(q:K))*p-C μ*(X*σ p)=-(M*E)
        rw [clock,map_mul]
        dsimp only [M]
        ring
      have small : (-(M*E)).natDegree<p.natDegree := by
        rw [natDegree_neg]
        refine natDegree_mul_le.trans_lt ?_
        rw [degM]
        omega
      have impossible := (polynomial_clock_shift_of_two_lost_coeffs p (by omega) y μ (q:K) μ₀
        (by rw [e]; exact small)).2
      rw [eq,Nat.cast_add,Nat.cast_one] at impossible
      have h : (q:K)+0=(q:K)+1 := by simpa only [add_zero] using impossible
      exact zero_ne_one (add_left_cancel h)
    refine ⟨p,degree,?_⟩
    intro n hn
    have pnow := congrArg (fun f : K[X] => f.eval n) ap
    have pnext := congrArg (fun f : K[X] => f.eval (n+1)) ap
    rw [eval_mul] at pnow pnext
    have sc : μ*n*p.eval (n+1)=(n+(q:K))*(y*p.eval n+E.eval n) := by
      simpa only [eval_mul,eval_C,eval_X,shiftEval,eM,eval_add,mul_assoc] using
        congrArg (fun f : K[X] => f.eval n) clock
    by_cases read : A.eval n=0
    · have a0 : a≠0 := by
        intro z
        have rr := read
        rw [eA,z,zero_mul,sub_zero] at rr
        exact az (by simp [A,z,rr])
      have nx : A.eval (n+1)≠0 := by
        intro z
        have z0 := read
        rw [eA] at z0
        rw [eA,mul_add,mul_one,← sub_sub,z0,zero_sub] at z
        exact a0 (neg_eq_zero.mp z)
      have vEq : p.eval (n+1)=v n := mul_left_cancel₀ nx (pnext.symm.trans (samples n hn).2.1.symm)
      have y0 : y≠0 := by
        rw [eA,sub_eq_zero] at read
        rw [read]
        exact mul_ne_zero a0 (paid n hn).1
      have ev := (samples n hn).2.2
      rw [vEq] at sc
      have eq := mul_left_cancel₀ (paid n hn).2.1 (sc.symm.trans ev)
      exact ⟨mul_left_cancel₀ y0 (add_right_cancel eq),vEq⟩
    · have uEq : p.eval n=u n := mul_left_cancel₀ read (pnow.symm.trans (samples n hn).1.symm)
      have ev := (samples n hn).2.2
      rw [uEq] at sc
      apply And.intro uEq
      apply mul_left_cancel₀ (mul_ne_zero μ₀ (paid n hn).1)
      exact sc.trans ev.symm

end RKResearch.Certified.Graded.Chronological
