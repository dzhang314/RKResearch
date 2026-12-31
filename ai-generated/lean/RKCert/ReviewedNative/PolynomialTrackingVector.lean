module

public import RKCert.ReviewedNative.PolynomialTracking

@[expose] public section

/-! # Coordinatewise Picard tracking of polynomial residuals

No commutativity of the time-dependent linear operators is needed.
More generally, every residual polynomial with positive degree in
the trajectory error preserves its vanishing-order filtration. -/
namespace RKResearch.Certified.PolynomialTracking.Vector
open Polynomial
open RKResearch.Certified.PolynomialTracking
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {ν : Type*}

/-- Every coefficient strictly below k vanishes in every component. -/
def Small (k : ℕ) (E : ν → K[X]) : Prop :=
  ∀ a n, n<k → (E a).coeff n=0

def evalVector (F : ν → K[X]) (x : K) : ν → K := fun a => (F a).eval x

theorem evalVector_sub (E F : ν → K[X]) (x : K) :
    evalVector (E-F) x = evalVector E x-evalVector F x := by
  funext a
  simp [evalVector]

def iterateVector (p : ℕ) (F : ν → K[X]) (N : (ν → K[X]) → ν → K[X]) :
    ℕ → ν → K[X]
  | 0 => fun a => C ((F a).coeff 0) + monomial 1 ((F a).coeff 1)
  | n+1 => fun a => C ((F a).coeff 0) +
      integrate p ((F a).derivative + N (iterateVector p F N n - F) a)

theorem iterateVector_degree (p : ℕ) (hp : 1≤p) (F : ν → K[X])
    (N : (ν → K[X]) → ν → K[X]) (n : ℕ) (a : ν) :
    (iterateVector p F N n a).natDegree≤p := by
  cases n with
  | zero =>
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_monomial_le _).trans hp))
  | succ n =>
    exact (natDegree_add_le _ _).trans (max_le (by simp) (integrate_degree _ _))

variable [CharZero K]

theorem iterateVector_error (p : ℕ) (F : ν → K[X]) (N : (ν → K[X]) → ν → K[X])
    (hF : ∀ a, (F a).natDegree≤p) (n : ℕ) (a : ν) :
    iterateVector p F N (n+1) a - F a =
      integrate p (N (iterateVector p F N n-F) a) := by
  rw [iterateVector]
  dsimp only
  rw [integrate_add, ←add_assoc, integrate_derivative p _ (hF a)]
  abel

theorem iterateVector_small (p : ℕ) (F : ν → K[X]) (N : (ν → K[X]) → ν → K[X])
    (hF : ∀ a, (F a).natDegree≤p) (hN : ∀ k E, Small k E → Small k (N E))
    (n : ℕ) : Small (n+2) (iterateVector p F N n-F) := by
  induction n with
  | zero =>
    intro a k hk
    have h : k=0 ∨ k=1 := by omega
    rcases h with rfl | rfl <;> simp [iterateVector, coeff_monomial,Pi.sub_apply]
  | succ n ih =>
    intro a k hk
    change (iterateVector p F N (n+1) a-F a).coeff k=0
    rw [iterateVector_error p F N hF]
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_integrate_succ]
      split
      · rw [hN (n+2) _ ih a k (by omega),zero_div]
      · rfl

/-- Exact termination only uses preservation of the filtration. -/
theorem exact_vector_tracking (p : ℕ) (hp : 2≤p) (F : ν → K[X])
    (N : (ν → K[X]) → ν → K[X]) (hF : ∀ a,(F a).natDegree≤p)
    (hN : ∀ k E, Small k E → Small k (N E)) :
    iterateVector p F N (p-1)=F := by
  have hs : p-1=(p-2)+1 := by omega
  funext a
  rw [hs,←sub_eq_zero,iterateVector_error p F N hF]
  have hv := hN (p-2+2) _ (iterateVector_small p F N hF hN (p-2))
  ext k
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_integrate_succ,coeff_zero]
    split
    · rw [hv a k (by omega),zero_div]
    · rfl

section Sampling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual nodal recurrence, using pointwise residual evaluations. -/
def sampledVector (p : ℕ) (c : ι → K) (F : ν → K[X])
    (f : K → (ν → K) → ν → K) : ℕ → ι → ν → K
  | 0 => fun i a => (F a).coeff 0+(F a).coeff 1*c i
  | n+1 => fun i a => (F a).coeff 0 + (sampledPrimitive p c
      (fun j => (F a).derivative.eval (c j) +
        f (c j) (sampledVector p c F f n j-evalVector F (c j)) a)).eval (c i)

omit [CharZero K] in
theorem sampledVector_exact (p M : ℕ) (hp : 1≤p) (hM : p≤M)
    (c : ι → K) (hc : Function.Injective c) (hcard : M<Fintype.card ι)
    (F : ν → K[X]) (hF : ∀ a,(F a).natDegree≤p)
    (N : (ν → K[X]) → ν → K[X])
    (f : K → (ν → K) → ν → K)
    (hdeg : ∀ E, (∀ a,(E a).natDegree≤p) → ∀ a,(N E a).natDegree≤M)
    (heval : ∀ E x a,(N E a).eval x=f x (evalVector E x) a)
    (n : ℕ) :
    sampledVector p c F f n = fun i => evalVector (iterateVector p F N n) (c i) := by
  induction n with
  | zero => funext i a; simp [sampledVector,iterateVector,evalVector,eval_monomial,mul_comm]
  | succ n ih =>
    funext i a
    rw [sampledVector,ih]
    dsimp only
    change _ = (C ((F a).coeff 0)+integrate p ((F a).derivative+N (iterateVector p F N n-F) a)).eval (c i)
    rw [eval_add,eval_C]
    have he : (fun j => (F a).derivative.eval (c j)+
          f (c j) (evalVector (iterateVector p F N n) (c j)-evalVector F (c j)) a) =
        (fun j => ((F a).derivative+N (iterateVector p F N n-F) a).eval (c j)) := by
      funext j
      rw [eval_add,heval,evalVector_sub]
    rw [he,sampledPrimitive_exact p c hc]
    apply lt_of_le_of_lt _ hcard
    apply (natDegree_add_le _ _).trans
    refine max_le (by have h := natDegree_derivative_le (F a); have hh := hF a; omega) (hdeg _ ?_ a)
    intro u
    exact (natDegree_sub_le _ _).trans (max_le (iterateVector_degree p hp F N n u) (hF u))

theorem sampledVector_endpoint (p M : ℕ) (hp : 2≤p) (hM : p≤M)
    (c : ι → K) (hc : Function.Injective c) (hcard : M<Fintype.card ι)
    (F : ν → K[X]) (hF : ∀ a,(F a).natDegree≤p)
    (N : (ν → K[X]) → ν → K[X]) (f : K → (ν → K) → ν → K)
    (hdeg : ∀ E, (∀ a,(E a).natDegree≤p) → ∀ a,(N E a).natDegree≤M)
    (heval : ∀ E x a,(N E a).eval x=f x (evalVector E x) a)
    (hsmall : ∀ k E, Small k E → Small k (N E)) (a : ν) :
    (F a).coeff 0+(sampledPrimitive p c
      (fun j => (F a).derivative.eval (c j)+f (c j)
        (sampledVector p c F f (p-2) j-evalVector F (c j)) a)).eval 1=(F a).eval 1 := by
  rw [sampledVector_exact p M (by omega) hM c hc hcard F hF N f hdeg heval]
  have he : (fun j => (F a).derivative.eval (c j)+f (c j)
      (evalVector (iterateVector p F N (p-2)) (c j)-evalVector F (c j)) a) =
      (fun j => ((F a).derivative+N (iterateVector p F N (p-2)-F) a).eval (c j)) := by
    funext j
    rw [eval_add,heval,evalVector_sub]
  rw [he,sampledPrimitive_exact p c hc]
  · have hh := congrFun (exact_vector_tracking p hp F N hF hsmall) a
    have hn : p-1=(p-2)+1 := by omega
    rw [hn,iterateVector] at hh
    simpa only [eval_add,eval_C] using congrArg (fun P : K[X]=>P.eval 1) hh
  · apply lt_of_le_of_lt _ hcard
    apply (natDegree_add_le _ _).trans
    refine max_le (by have h := natDegree_derivative_le (F a); have hh := hF a; omega) (hdeg _ ?_ a)
    intro u
    exact (natDegree_sub_le _ _).trans (max_le (iterateVector_degree p (by omega) F N _ u) (hF u))

end Sampling

section PolynomialResidual
variable {σ : Type*} [Fintype σ]

/-- A finite sum of monomials, with polynomial time-dependent
coefficients and a list of state coordinates for each monomial. -/
def polynomialResidual (B : ν → σ → K[X]) (factors : σ → List ν)
    (E : ν → K[X]) (a : ν) : K[X] :=
  ∑ j, B a j * ((factors j).map E).prod

def evalResidual (B : ν → σ → K[X]) (factors : σ → List ν)
    (x : K) (e : ν → K) (a : ν) : K :=
  ∑ j, (B a j).eval x * ((factors j).map e).prod

omit [CharZero K] in
theorem coeff_mul_small (k : ℕ) (D E : K[X]) (hE : ∀ i<k,E.coeff i=0) :
    ∀ n<k,(D*E).coeff n=0 := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  have hh := Finset.mem_antidiagonal.mp ha
  rw [hE a.2 (by omega),mul_zero]

omit [CharZero K] in
/-- A positive-degree monomial preserves the low-coefficient zero
filter even if the coefficient polynomial is not constant in time. -/
theorem residual_small (B : ν → σ → K[X]) (factors : σ → List ν)
    (hn : ∀ j, factors j≠[]) (k : ℕ) (E : ν → K[X]) (hE : Small k E) :
    Small k (polynomialResidual B factors E) := by
  intro a n hnk
  rw [polynomialResidual,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  cases e : factors j with
  | nil => exact (hn j e).elim
  | cons u rest =>
    simp only [List.map_cons,List.prod_cons]
    rw [←mul_assoc,mul_comm (B a j) (E u),mul_assoc]
    rw [mul_comm (E u)]
    exact coeff_mul_small k _ _ (hE u) n hnk

omit [CharZero K] in
theorem listProduct_degree (p : ℕ) (E : ν → K[X]) (hE : ∀ a,(E a).natDegree≤p)
    (l : List ν) : (l.map E).prod.natDegree≤l.length*p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.add_mul,one_mul]
    exact natDegree_mul_le.trans (by have := hE a; omega)

omit [CharZero K] in
theorem residual_degree (p r d : ℕ) (B : ν → σ → K[X]) (factors : σ → List ν)
    (hB : ∀ a j,(B a j).natDegree≤r) (hd : ∀ j,(factors j).length≤d)
    (E : ν → K[X]) (hE : ∀ a,(E a).natDegree≤p) (a : ν) :
    (polynomialResidual B factors E a).natDegree≤d*p+r := by
  unfold polynomialResidual
  apply natDegree_sum_le_of_forall_le
  intro j _
  have h := (listProduct_degree p E hE (factors j)).trans (Nat.mul_le_mul_right p (hd j))
  exact natDegree_mul_le.trans (by have := hB a j; omega)

omit [CharZero K] in
theorem eval_residual (B : ν → σ → K[X]) (factors : σ → List ν)
    (E : ν → K[X]) (x : K) (a : ν) :
    (polynomialResidual B factors E a).eval x = evalResidual B factors x (evalVector E x) a := by
  unfold polynomialResidual evalResidual
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul]
  congr 1
  induction (factors j) with
  | nil => simp
  | cons u rest ih => simp only [List.map_cons,List.prod_cons,eval_mul,ih,evalVector]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polynomial nonlinearities in the error, of degree ≤d, and
coefficient polynomials of time degree ≤r. The sufficient number of
distinct samples is dp+r+1; d=1 gives arbitrary matrix polynomials. -/
theorem polynomial_residual_endpoint (p r d : ℕ) (hp : 2≤p) (hd0 : 1≤d)
    (c : ι → K) (hc : Function.Injective c) (hcard : d*p+r<Fintype.card ι)
    (F : ν → K[X]) (hF : ∀ a,(F a).natDegree≤p)
    (B : ν → σ → K[X]) (factors : σ → List ν) (hn : ∀ j,factors j≠[])
    (hB : ∀ a j,(B a j).natDegree≤r) (hd : ∀ j,(factors j).length≤d) (a : ν) :
    (F a).coeff 0+(sampledPrimitive p c
      (fun j => (F a).derivative.eval (c j)+evalResidual B factors (c j)
         (sampledVector p c F (evalResidual B factors) (p-2) j-evalVector F (c j)) a)).eval 1 =
        (F a).eval 1 := by
  refine sampledVector_endpoint p (d*p+r) hp ?_ c hc hcard F hF (polynomialResidual B factors)
    (evalResidual B factors) ?_ ?_ ?_ a
  · have h := Nat.mul_le_mul_right p hd0
    simp at h
    omega
  · exact residual_degree p r d B factors hB hd
  · exact eval_residual B factors
  · exact residual_small B factors hn

end PolynomialResidual


section MatrixResidual
variable [Fintype ν] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Time-dependent matrix damping requires no extra nodes beyond
the scalar case. Matrix coefficients may fail to commute. -/
theorem matrix_residual_endpoint (p r : ℕ) (hp : 2≤p)
    (c : ι→K) (hc : Function.Injective c) (hcard : p+r<Fintype.card ι)
    (F : ν→K[X]) (hF : ∀ a,(F a).natDegree≤p)
    (D : ν→ν→K[X]) (hD : ∀ a j,(D a j).natDegree≤r) (a : ν) :
    let f := fun x (e : ν→K) a => ∑ j, (D a j).eval x*e j
    (F a).coeff 0+(sampledPrimitive p c
      (fun j => (F a).derivative.eval (c j)+f (c j)
        (sampledVector p c F f (p-2) j-evalVector F (c j)) a)).eval 1=(F a).eval 1 := by
  have h := polynomial_residual_endpoint p r 1 hp (by omega) c hc (by simpa using hcard)
      F hF D (fun j=>[j]) (by simp) hD (by simp) a
  have he : evalResidual D (fun j=>[j])=(fun x (e : ν→K) a=>∑ j,(D a j).eval x*e j) := by
    funext x e a
    simp [evalResidual]
  rw [he] at h
  exact h

end MatrixResidual

end
end RKResearch.Certified.PolynomialTracking.Vector
