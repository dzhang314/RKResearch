module

public import RKCert.ReviewedNative.Chronological.TreeCoordinate
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import RKCert.ReviewedNative.Chronological.SquareCircuitPolynomial

@[expose] public section

namespace RKResearch.Certified.Graded.DenseLift

open Polynomial RKResearch FiniteRootedTree
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section

variable {K : Type*} [Field K]

/-- Polynomials in the step variable with polynomial time coefficients. -/
abbrev Bivar (K : Type*) [Field K] := Polynomial K[X]

/-- Time degree at most step degree. -/
def TimeGraded (P : Bivar K) : Prop := ∀ m, (P.coeff m).natDegree ≤ m

theorem graded_zero : TimeGraded (0 : Bivar K) := by
  intro m; simp

theorem graded_one : TimeGraded (1 : Bivar K) := by
  intro m
  rw [coeff_one]
  split <;> simp

theorem TimeGraded.add {P Q : Bivar K} (hP : TimeGraded P) (hQ : TimeGraded Q) :
    TimeGraded (P+Q) := by
  intro m
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hP m) (hQ m)

theorem TimeGraded.mul {P Q : Bivar K} (hP : TimeGraded P) (hQ : TimeGraded Q) :
    TimeGraded (P*Q) := by
  intro m
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := Finset.mem_antidiagonal.mp hi
  exact (natDegree_mul_le_of_le (hP i.1) (hQ i.2)).trans (by omega)

theorem graded_field (y : FiniteRootedTree → Bivar K) (hy : ∀ t, TimeGraded (y t))
    (t : FiniteRootedTree) : TimeGraded (TreeCoordinate.field y t) := by
  induction t with
  | leaf => exact graded_one
  | butcherProduct t u ht hu => exact ht.mul (hy u)

theorem graded_differential (y z : FiniteRootedTree → Bivar K)
    (hy : ∀ t, TimeGraded (y t)) (hz : ∀ t, TimeGraded (z t))
    (t : FiniteRootedTree) : TimeGraded (TreeCoordinate.differential y z t) := by
  induction t with
  | leaf => exact graded_zero
  | butcherProduct t u ht hu => exact (ht.mul (hy u)).add ((graded_field y hy t).mul (hz u))

/-- Multiplication by the step variable imposes the strict time grade
bound used by the graded linear solver. -/
theorem graded_rhs {P : Bivar K} (hP : TimeGraded P) :
    (Polynomial.X*P).coeff 0=0 ∧ ∀ m, ((Polynomial.X*P).coeff (m+1)).natDegree≤m := by
  constructor
  · simp
  · intro m
    rw [mul_comm,coeff_mul_X]
    exact hP m

/-- Coefficientwise lifting of a time linear operator, preserving the
outer (step) exponent. -/
def timeLift (L : K[X] →ₗ[K] K[X]) (P : Bivar K) : Bivar K :=
  P.sum fun n q => monomial n (L q)

@[simp] theorem timeLift_coeff (L : K[X] →ₗ[K] K[X]) (P : Bivar K) (n : ℕ) :
    (timeLift L P).coeff n=L (P.coeff n) := by
  unfold timeLift Polynomial.sum
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m hm hmn; exact coeff_monomial_of_ne _ (Ne.symm hmn)
  · intro hn; simp [Polynomial.notMem_support_iff.mp hn]

theorem timeLift_monomial (L : K[X] →ₗ[K] K[X]) (n : ℕ) (q : K[X]) :
    timeLift L (monomial n q)=monomial n (L q) := by
  apply Polynomial.ext
  intro m
  rw [timeLift_coeff]
  by_cases h : n=m <;> simp [coeff_monomial,h]

theorem timeLift_add (L : K[X] →ₗ[K] K[X]) (P Q : Bivar K) :
    timeLift L (P+Q)=timeLift L P+timeLift L Q := by
  ext m
  simp

theorem timeLift_sub (L : K[X] →ₗ[K] K[X]) (P Q : Bivar K) :
    timeLift L (P-Q)=timeLift L P-timeLift L Q := by
  ext m
  simp

/-- Step-order agreement, expressed as equality of the retained
coefficients. -/
def Agree {R : Type*} [Semiring R] (k : ℕ) (P Q : R[X]) : Prop := ∀ m < k, P.coeff m=Q.coeff m

theorem agree_iff_dvd {R : Type*} [CommRing R] (k : ℕ) (P Q : R[X]) :
    Agree k P Q ↔ (Polynomial.X : R[X])^k ∣ P-Q := by
  rw [Polynomial.X_pow_dvd_iff]
  simp [Agree,sub_eq_zero]

theorem Agree.timeLift {k : ℕ} {P Q : Bivar K} (h : Agree k P Q) (L : K[X] →ₗ[K] K[X]) :
    Agree k (timeLift L P) (timeLift L Q) := by
  intro m hm
  simp [h m hm]

theorem Agree.add {R : Type*} [Semiring R] {k : ℕ} {P Q U V : R[X]} (h : Agree k P Q) (g : Agree k U V) :
    Agree k (P+U) (Q+V) := by
  intro m hm; simp [h m hm,g m hm]

theorem Agree.mul {R : Type*} [Semiring R] {k : ℕ} {P Q U V : R[X]} (h : Agree k P Q) (g : Agree k U V) :
    Agree k (P*U) (Q*V) := by
  intro m hm
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_antidiagonal.mp hi
  rw [h i.1 (by omega),g i.2 (by omega)]

/-- Integrating the strictly graded RHS restores the weak grading. -/
theorem graded_primitive {P : Bivar K} (h0 : P.coeff 0=0)
    (h : ∀ m, (P.coeff (m+1)).natDegree≤m) :
    TimeGraded (timeLift primitive P) := by
  intro m
  rw [timeLift_coeff]
  cases m with
  | zero => simp [h0]
  | succ m => exact primitive_natDegree_le (h m)

/-- Both step and time monomials of the exact universal tree trajectory. -/
def exactTrajectory (t : FiniteRootedTree) : Bivar K :=
  monomial (t.order : ℕ) (TreeCoordinate.exactCurve t)

theorem trajectory_graded (t : FiniteRootedTree) : TimeGraded (exactTrajectory (K:=K) t) := by
  intro m
  unfold exactTrajectory
  by_cases h : (t.order : ℕ)=m
  · subst m
    rw [coeff_monomial_same]
    exact natDegree_monomial_le _
  · rw [coeff_monomial_of_ne _ (Ne.symm h)]
    simp

theorem field_trajectory (t : FiniteRootedTree) :
    TreeCoordinate.field (exactTrajectory (K:=K)) t =
      monomial ((t.order : ℕ)-1) (TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) t) := by
  induction t with
  | leaf => simp [TreeCoordinate.field]
  | butcherProduct t u ht hu =>
    rw [TreeCoordinate.field,ht,exactTrajectory,monomial_mul_monomial,TreeCoordinate.field]
    congr 1
    · simp only [order,PNat.add_coe]
      have := t.order.pos
      apply congrArg monomial
      omega

theorem trajectory_integral (t : FiniteRootedTree) :
    timeLift primitive (Polynomial.X * TreeCoordinate.field (exactTrajectory (K:=K)) t) =
      exactTrajectory t := by
  rw [field_trajectory, X_mul_monomial,timeLift_monomial,TreeCoordinate.exactCurve_integral,exactTrajectory]
  have ho : (t.order : ℕ)-1+1 = (t.order : ℕ) := by have := t.order.pos; omega
  rw [ho]

/-- A grade-k perturbation alters the RHS only by its linearization
through step degree 2k; the remainder carries at least 2k+1 factors
of the step variable. -/
theorem rhs_taylor {R : Type*} [CommRing R] (y z : FiniteRootedTree→R[X]) (k : ℕ)
    (hz : ∀ t, Agree k (z t) 0) (t : FiniteRootedTree) :
    Agree (2*k+1)
      (Polynomial.X * TreeCoordinate.field (y+z) t)
      (Polynomial.X * (TreeCoordinate.field y t+TreeCoordinate.differential y z t)) := by
  let I : Ideal (R[X]) := Ideal.span {(Polynomial.X : R[X])^k}
  have hmem (t : FiniteRootedTree) : z t ∈ I := by
    have h := (agree_iff_dvd k (z t) 0).mp (hz t)
    simpa [I,Ideal.mem_span_singleton] using h
  have hr := TreeCoordinate.field_taylor I y z hmem t
  have hr' : (Polynomial.X : R[X])^(2*k) ∣
      TreeCoordinate.field (y+z) t-TreeCoordinate.field y t-TreeCoordinate.differential y z t := by
    simpa [I,Ideal.span_singleton_mul_span_singleton,Ideal.mem_span_singleton,← pow_add,two_mul] using hr
  rw [agree_iff_dvd]
  obtain ⟨q,hq⟩ := hr'
  refine ⟨q,?_⟩
  rw [pow_succ]
  calc
    _ = Polynomial.X * (TreeCoordinate.field (y+z) t-TreeCoordinate.field y t-
      TreeCoordinate.differential y z t) := by ring
    _ = _ := by rw [hq]; ring

/-- Specializing time commutes with all ring operations, with exact
coefficientwise evaluation. -/
def timeEval (x : K) : Bivar K →+* K[X] :=
  Polynomial.mapRingHom (Polynomial.evalRingHom x)

@[simp] theorem timeEval_coeff (x : K) (P : Bivar K) (m : ℕ) :
    (timeEval x P).coeff m=(P.coeff m).eval x := by
  simp [timeEval]

theorem timeEval_field (x : K) (y : FiniteRootedTree→Bivar K) (t : FiniteRootedTree) :
    timeEval x (TreeCoordinate.field y t) =
      TreeCoordinate.field (fun u => timeEval x (y u)) t := by
  induction t with
  | leaf => simp [TreeCoordinate.field]
  | butcherProduct t u ht hu => simp [TreeCoordinate.field,ht]

theorem timeEval_step (x : K) (P : Bivar K) :
    timeEval x (Polynomial.X*P)=Polynomial.X*timeEval x P := by
  simp [timeEval]


theorem Agree.trans {S : Type*} [Semiring S] {k : ℕ} {P Q R : S[X]} (h : Agree k P Q) (g : Agree k Q R) :
    Agree k P R := fun m hm => (h m hm).trans (g m hm)

theorem Agree.symm {S : Type*} [Semiring S] {k : ℕ} {P Q : S[X]} (h : Agree k P Q) : Agree k Q P :=
  fun m hm => (h m hm).symm

theorem Agree.mono {S : Type*} [Semiring S] {j k : ℕ} {P Q : S[X]} (h : Agree k P Q) (hj : j≤k) :
    Agree j P Q := fun m hm => h m (hm.trans_le hj)

theorem Agree.sub {R : Type*} [Ring R] {k : ℕ} {P Q U V : R[X]} (h : Agree k P Q) (g : Agree k U V) :
    Agree k (P-U) (Q-V) := by
  intro m hm
  simp [h m hm,g m hm]

theorem agree_refl {R : Type*} [Semiring R] (k : ℕ) (P : R[X]) : Agree k P P := fun _ _ => rfl

theorem agree_step {R : Type*} [CommSemiring R] {k : ℕ} {P Q : R[X]} (h : Agree k P Q) :
    Agree (k+1) (Polynomial.X*P) (Polynomial.X*Q) := by
  intro m hm
  cases m with
  | zero => simp
  | succ m =>
    rw [mul_comm (Polynomial.X : R[X]),mul_comm (Polynomial.X : R[X]),coeff_mul_X,coeff_mul_X]
    exact h m (by omega)

theorem agree_field {R : Type*} [CommSemiring R] {k : ℕ} {y z : FiniteRootedTree→R[X]}
    (h : ∀ t, Agree k (y t) (z t)) (t : FiniteRootedTree) :
    Agree k (TreeCoordinate.field y t) (TreeCoordinate.field z t) := by
  induction t with
  | leaf => exact agree_refl _ _
  | butcherProduct t u ht hu => exact ht.mul (h u)

/-- A dense predictor whose time degree is bounded by k and which
agrees through step degree k is automatically time graded. -/
theorem predictor_graded (P : Bivar K) (k : ℕ) (t : FiniteRootedTree)
    (hdeg : ∀ m, (P.coeff m).natDegree≤k)
    (hp : Agree (k+1) P (exactTrajectory t)) : TimeGraded P := by
  intro m
  by_cases hm : m≤k
  · rw [hp m (by omega)]
    exact trajectory_graded t m
  · exact (hdeg m).trans (by omega)

theorem graded_time_derivative {P : Bivar K} (hP : TimeGraded P) :
    (timeLift derivative P).coeff 0=0 ∧
      ∀ m, ((timeLift derivative P).coeff (m+1)).natDegree≤m := by
  constructor
  · rw [timeLift_coeff,eq_C_of_natDegree_le_zero (hP 0),derivative_C]
  · intro m
    rw [timeLift_coeff]
    exact (natDegree_derivative_le _).trans (by have := hP (m+1); omega)

/-- Differentiating the exact trajectory yields the universal RHS. -/
theorem trajectory_derivative [CharZero K] (t : FiniteRootedTree) :
    timeLift derivative (exactTrajectory (K:=K) t) =
      Polynomial.X*TreeCoordinate.field (exactTrajectory (K:=K)) t := by
  rw [← trajectory_integral t]
  apply Polynomial.ext
  intro m
  simp only [timeLift_coeff,SquareCircuit.derivative_primitive]

/-- The un-interpolated residual of a dense predictor of order k has
step valuation at least k+1. -/
theorem predictor_residual [CharZero K] (k : ℕ) (y : FiniteRootedTree→Bivar K)
    (hy : ∀ t, Agree (k+1) (y t) (exactTrajectory t))
    (t : FiniteRootedTree) :
    Agree (k+1) (Polynomial.X*TreeCoordinate.field y t-timeLift derivative (y t)) 0 := by
  have h := (agree_step (agree_field hy t)).mono (show k+1≤k+2 by omega)
  have h' := (hy t).timeLift derivative
  have hr := h.sub h'
  rw [trajectory_derivative,sub_self] at hr
  exact hr


end
end RKResearch.Certified.Graded.DenseLift
