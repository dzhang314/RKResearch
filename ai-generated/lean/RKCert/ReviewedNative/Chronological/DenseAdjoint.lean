module

public import RKCert.ReviewedNative.Chronological.DenseSchedule

@[expose] public section

namespace RKResearch.Certified.Graded.DenseLift

open Polynomial Matrix
open scoped Polynomial Matrix
noncomputable section

variable {K : Type*} [Field K]

/-- Time reflection, independent of the step parameter. -/
def reflectOp : K[X] →ₗ[K] K[X] where
  toFun P := P.comp (1-X)
  map_add' P Q := by simp [add_comp]
  map_smul' a P := by simp [smul_comp]

def timeReflect : Bivar K → Bivar K := timeLift reflectOp

theorem timeReflect_coeff (P : Bivar K) (m : ℕ) :
    (timeReflect P).coeff m=(P.coeff m).comp (1-X) := by
  rw [timeReflect,timeLift_coeff]
  rfl

theorem timeReflect_grade (P : Bivar K) (m n : ℕ) (h : (P.coeff m).natDegree≤n) :
    ((timeReflect P).coeff m).natDegree≤n := by
  rw [timeReflect_coeff]
  exact natDegree_comp_le.trans (by
    have H : (1-(X : K[X])).natDegree≤1 := by
      exact (natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) (by simp)).trans (by simp)
    exact (Nat.mul_le_mul h H).trans (by simp))

theorem timeReflect_eval (P : Bivar K) (x : K) :
    timeEval x (timeReflect P)=timeEval (1-x) P := by
  apply Polynomial.ext
  intro m
  rw [timeEval_coeff,timeEval_coeff,timeReflect_coeff,eval_comp]
  simp

theorem timeReflect_mul (P Q : Bivar K) :
    timeReflect (P*Q)=timeReflect P*timeReflect Q := by
  apply Polynomial.ext
  intro m
  rw [timeReflect_coeff,coeff_mul,coeff_mul]
  change (reflectOp (∑ i ∈ Finset.antidiagonal m, P.coeff i.1 * Q.coeff i.2)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (P.coeff i.1 * Q.coeff i.2).comp (1-X) = _
  simp [mul_comp,timeReflect_coeff]

theorem timeReflect_derivative (P : Bivar K) :
    timeLift derivative (timeReflect P)= -timeReflect (timeLift derivative P) := by
  apply Polynomial.ext
  intro m
  rw [timeLift_coeff,timeReflect_coeff,coeff_neg,timeReflect_coeff,timeLift_coeff]
  simpa using derivative_comp_one_sub_X (P.coeff m)

theorem timeDerivative_mul (P Q : Bivar K) :
    timeLift derivative (P*Q)=timeLift derivative P*Q+P*timeLift derivative Q := by
  apply Polynomial.ext
  intro m
  simp only [timeLift_coeff,coeff_mul,coeff_add,map_sum,derivative_mul]
  rw [Finset.sum_add_distrib]

/-- Two errors of valuations a and b have product valuation at least a+b. -/
theorem agree_zero_mul {R : Type*} [CommRing R] {P Q : R[X]} {a b : ℕ}
    (hP : Agree a P 0) (hQ : Agree b Q 0) : Agree (a+b) (P*Q) 0 := by
  intro m hm
  rw [coeff_mul,coeff_zero]
  apply Finset.sum_eq_zero
  intro i hi
  have H := Finset.mem_antidiagonal.mp hi
  by_cases h : i.1<a
  · rw [hP _ h,coeff_zero,zero_mul]
  · rw [hQ _ (by omega),coeff_zero,mul_zero]

/-- Fundamental theorem of calculus for step-polynomial-valued time
polynomials. No real analytic hypotheses are required. -/
theorem timeIntegral_derivative [CharZero K] (P : Bivar K) :
    timeEval 1 (timeLift primitive (timeLift derivative P))=timeEval 1 P-timeEval 0 P := by
  apply Polynomial.ext
  intro m
  simp only [timeEval_coeff,timeLift_coeff,coeff_sub]
  have H : primitive ((P.coeff m).derivative)=P.coeff m-C ((P.coeff m).eval 0) := by
    have h : derivative (P.coeff m-C ((P.coeff m).eval 0)) = derivative (P.coeff m) := by simp
    rw [← h]
    apply primitive_derivative
    simp [coeff_zero_eq_eval_zero]
  rw [H,eval_sub,eval_C]

variable {η : Type*} [Fintype η]

theorem timeLift_sum (L : K[X] →ₗ[K] K[X]) (P : η→Bivar K) :
    timeLift L (∑ i, P i)=∑ i, timeLift L (P i) := by
  apply Polynomial.ext
  intro m
  simp only [timeLift_coeff,finsetSum_coeff,map_sum]

/-- The derivative of the dot product is the pairing with both
derivatives. -/
theorem timeDerivative_pair (U V : η→Bivar K) :
    timeLift derivative (∑ i, V i*U i)=
      ∑ i, (timeLift derivative (V i)*U i+V i*timeLift derivative (U i)) := by
  rw [timeLift_sum]
  simp only [timeDerivative_mul]

/-- Transposition cancels the two occurrences of a Jacobian in the
derivative of the pairing. -/
theorem adjoint_cancel (M : Matrix η η (Bivar K)) (U V : η→Bivar K) :
    (∑ i, (∑ j, M j i*V j)*U i) = ∑ i, V i*(∑ j, M i j*U j) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Adjoint error identity modulo the target step order. The forward
residual has valuation a; the adjoint residual has valuation b.
Their product cannot influence any coefficient below a+b. -/
theorem adjoint_derivative [CharZero K] (k a b : ℕ) (M : Matrix η η (Bivar K))
    (U V F : η→Bivar K)
    (hk : k≤a+b)
    (hU : ∀ i, Agree a (U i) 0)
    (hF : ∀ i, Agree k (timeLift derivative (U i)) (F i+∑ j,M i j*U j))
    (hV : ∀ i, Agree b (timeLift derivative (V i)+∑ j,M j i*V j) 0) :
    Agree k (timeLift derivative (∑ i,V i*U i)) (∑ i,V i*F i) := by
  classical
  rw [timeDerivative_pair]
  have H : Agree k (∑ i, (timeLift derivative (V i)*U i+V i*timeLift derivative (U i)))
      (∑ i, (timeLift derivative (V i)*U i+V i*(F i+∑ j,M i j*U j))) := by
    apply agree_sum
    intro i
    exact (agree_refl k _).add ((agree_refl k _).mul (hF i))
  apply H.trans
  have E (i : η) : Agree k ((timeLift derivative (V i)+∑ j,M j i*V j)*U i) 0 := by
    have H' := agree_zero_mul (hV i) (hU i)
    exact H'.mono (by omega)
  have G := agree_sum E
  have G' : Agree k (∑ i, (timeLift derivative (V i)+∑ j,M j i*V j)*U i) 0 := by
    simpa using G
  have R : (∑ i, (timeLift derivative (V i)*U i+V i*(F i+∑ j,M i j*U j))) =
      (∑ i, (timeLift derivative (V i)+∑ j,M j i*V j)*U i)+(∑ i,V i*F i) := by
    simp only [mul_add, add_mul,Finset.sum_add_distrib]
    rw [adjoint_cancel]
    ring
  rw [R]
  simpa using G'.add (agree_refl k (∑ i,V i*F i))

/-- Integrated adjoint identity, valid in any characteristic-zero
field. Only the endpoint value of the forward error is retained. -/
theorem adjoint_endpoint [CharZero K] (k a b : ℕ) (M : Matrix η η (Bivar K))
    (U V F : η→Bivar K)
    (hk : k≤a+b) (hU : ∀ i, Agree a (U i) 0)
    (h0 : ∀ i, timeEval 0 (U i)=0)
    (hF : ∀ i, Agree k (timeLift derivative (U i)) (F i+∑ j,M i j*U j))
    (hV : ∀ i, Agree b (timeLift derivative (V i)+∑ j,M j i*V j) 0) :
    Agree k (∑ i,timeEval 1 (V i)*timeEval 1 (U i))
      (timeEval 1 (timeLift primitive (∑ i,V i*F i))) := by
  have H := timeEval_agree 1 ((adjoint_derivative k a b M U V F hk hU hF hV).timeLift primitive)
  rw [timeIntegral_derivative] at H
  simpa [map_sum,map_mul,h0] using H


theorem timeReflect_involutive (P : Bivar K) : timeReflect (timeReflect P)=P := by
  apply Polynomial.ext
  intro m
  rw [timeReflect_coeff,timeReflect_coeff,comp_assoc]
  have H : (1-(X : K[X])).comp (1-X)=X := by simp [sub_comp]
  rw [H,comp_X]

theorem timeReflect_agree {k : ℕ} {P Q : Bivar K} (h : Agree k P Q) :
    Agree k (timeReflect P) (timeReflect Q) := h.timeLift reflectOp

theorem timeReflect_sum (P : η→Bivar K) :
    timeReflect (∑ i,P i)=∑ i,timeReflect (P i) := timeLift_sum reflectOp P

/-- Reflect a forward homogeneous linear system for the transposed
Jacobian to obtain the backward adjoint residual. -/
theorem reflected_adjoint_residual (b : ℕ) (M : Matrix η η (Bivar K))
    (V : η→Bivar K)
    (h : ∀ i, Agree b (timeLift derivative (V i))
       (∑ j, timeReflect (M j i)*V j)) :
    ∀ i, Agree b (timeLift derivative (timeReflect (V i))+
      ∑ j,M j i*timeReflect (V j)) 0 := by
  intro i
  have H := timeReflect_agree (h i)
  rw [timeReflect_sum] at H
  simp only [timeReflect_mul,timeReflect_involutive] at H
  have G := (agree_refl b (∑ j,M j i*timeReflect (V j))).sub H
  rw [sub_self] at G
  rw [timeReflect_derivative]
  convert G using 1; ring

/-- Endpoint pairing with an adjoint computed in forward time,
avoiding integration backward at any stage of the algorithm. -/
theorem reflected_endpoint [CharZero K] (k a b : ℕ) (M : Matrix η η (Bivar K))
    (U V F : η→Bivar K) (v : η→K[X])
    (hk : k≤a+b) (hU : ∀ i, Agree a (U i) 0)
    (h0 : ∀ i, timeEval 0 (U i)=0)
    (hF : ∀ i, Agree k (timeLift derivative (U i)) (F i+∑ j,M i j*U j))
    (hV : ∀ i, Agree b (timeLift derivative (V i)) (∑ j,timeReflect (M j i)*V j))
    (hv : ∀ i, timeEval 0 (V i)=v i) :
    Agree k (∑ i, v i*timeEval 1 (U i))
      (timeEval 1 (timeLift primitive (∑ i,timeReflect (V i)*F i))) := by
  have H := adjoint_endpoint k a b M U (fun i => timeReflect (V i)) F hk hU h0 hF
    (reflected_adjoint_residual b M V hV)
  simpa [timeReflect_eval,hv] using H


end
end RKResearch.Certified.Graded.DenseLift
