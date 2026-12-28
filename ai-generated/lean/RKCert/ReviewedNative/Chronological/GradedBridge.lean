module
public import RKCert.ReviewedNative.Chronological.DenseInterpolation
public import RKCert.ReviewedNative.Chronological.DenseJacobian
public import RKCert.ReviewedNative.Chronological.GradedRecurrence
@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift
open Polynomial Finset Matrix RKResearch FiniteRootedTree
open scoped Polynomial FiniteRootedTree Matrix
open SquareCircuit
noncomputable section

theorem shifted_coeff_mul {R : Type*} [Semiring R] (P Q : R[X]) (v m : ℕ)
    (hP : P.coeff 0=0) (hQ : ∀ r<v, Q.coeff r=0) :
    (P*Q).coeff (v+m) = ∑ g ∈ range m, P.coeff (g+1)*Q.coeff (v+(m-(g+1))) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_subset (show range (m+1) ⊆ range (v+m+1) from range_mono (by omega))]
  · rw [Finset.sum_range_succ']
    simp only [hP,zero_mul,add_zero]
    apply Finset.sum_congr rfl
    intro g hg
    have hg' := Finset.mem_range.mp hg
    congr 2
    omega
  · intro g hg hgm
    have hg' := Finset.mem_range.mp hg
    have hgm' : m+1≤g := by simpa using hgm
    rw [hQ _ (by omega), mul_zero]

theorem list_finRange_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

variable {K : Type*} [Field K]

theorem coefficient_time_expansion (P : K[X]) (d : ℕ) (hP : P.natDegree<d) (Q : K[X]) :
    P*Q = ∑ e : Fin d, P.coeff e.val • (Polynomial.X^e.val*Q) := by
  rw [Fin.sum_univ_eq_sum_range (fun e => P.coeff e • (Polynomial.X^e*Q))]
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' hP, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  simp [Algebra.smul_def,mul_assoc]

theorem coefficient_site_expansion (P : K[X]) (d : ℕ) (hP : P.natDegree<d) (x q : K) :
    P.eval x*q = ∑ e : Fin d, P.coeff e.val*x^e.val*q := by
  have h := congrArg (fun H : K[X] => H.eval x) (coefficient_time_expansion P d hP (Polynomial.C q))
  simpa [Polynomial.eval_finsetSum,Algebra.smul_def,mul_assoc,mul_comm q] using h

variable {η : Type*} [Fintype η] [DecidableEq η]

/-- The matrix of scalar coefficients associated with a strict graded polynomial matrix. -/
def gradedMatrix (M : Matrix η η (Bivar K)) (a : GradedLetter) : Matrix η η K :=
  fun i j => ((M i j).coeff a.grade).coeff a.exponent

def StrictGrade (M : Matrix η η (Bivar K)) : Prop :=
  (∀ i j, (M i j).coeff 0=0) ∧ ∀ i j g, ((M i j).coeff (g+1)).natDegree≤g

set_option maxHeartbeats 1000000 in
theorem model_shifted_rec (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (f u : η→Bivar K) (v w : ℕ)
    (hf : ∀ i r, r<v → (f i).coeff r=0)
    (hu : ∀ i r, r<v → (u i).coeff r=0)
    (eqn : ∀ i, Agree (v+w+1) (u i)
      (∑ j, M i j*(f j+timeLift primitive (u j)))) :
    SolvesRecurrence primitive (LinearMap.mulLeft K Polynomial.X) (gradedMatrix M)
      (fun m i => (f i).coeff (v+m)) (fun m i => (u i).coeff (v+m)) w := by
  intro m hm
  funext i
  simp only [list_finRange_sum,Finset.sum_apply,coeffStep_time,Pi.add_apply]
  rw [eqn i (v+m) (by omega), finsetSum_coeff]
  have hz (j : η) (r : ℕ) (hr : r<v) : (f j+timeLift primitive (u j)).coeff r=0 := by
    simp [hf j r hr,hu j r hr]
  simp_rw [shifted_coeff_mul _ _ v m (hM.1 i _) (hz _),coeff_add,timeLift_coeff]
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun g => ∑ j, (M i j).coeff (g+1)*
    ((f j).coeff (v+(m-(g+1)))+primitive ((u j).coeff (v+(m-(g+1))))))]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact coefficient_time_expansion _ (g.val+1) (by have := hM.2 i j g.val; omega) _

section Site
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Encode the time polynomial at each relative degree with a fixed linear circuit map. -/
def siteLift (E : K[X] →ₗ[K] (ι→K)) (P : Bivar K) (s : ι) : K[X] :=
  P.sum fun n q => monomial n (E q s)

@[simp] theorem siteLift_coeff (E : K[X] →ₗ[K] (ι→K)) (P : Bivar K) (s : ι) (n : ℕ) :
    (siteLift E P s).coeff n=E (P.coeff n) s := by
  unfold siteLift Polynomial.sum
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m hm hmn; exact coeff_monomial_of_ne _ (Ne.symm hmn)
  · intro hn; simp [Polynomial.notMem_support_iff.mp hn]

def siteMix (B : Matrix ι ι K) (u : ι→K[X]) (s : ι) : K[X] :=
  ∑ t, B s t • u t

@[simp] theorem siteMix_coeff (B : Matrix ι ι K) (u : ι→K[X]) (s : ι) (n : ℕ) :
    (siteMix B u s).coeff n=B.mulVec (fun t => (u t).coeff n) s := by
  simp [siteMix,Matrix.mulVec,dotProduct,finsetSum_coeff,Algebra.smul_def,coeff_C_mul]

set_option maxHeartbeats 1000000 in
theorem site_shifted_rec (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (clock : ι→K) (B : Matrix ι ι K) (E : K[X] →ₗ[K] (ι→K))
    (f : η→Bivar K) (u : η→ι→K[X]) (v w : ℕ)
    (hf : ∀ i r, r<v → (f i).coeff r=0)
    (hu : ∀ i s r, r<v → (u i s).coeff r=0)
    (eqn : ∀ i s m, m<v+w+1 → (u i s).coeff m =
      (∑ j, timeEval (clock s) (M i j)*(siteLift E (f j) s+siteMix B (u j) s)).coeff m) :
    SolvesRecurrence B.mulVecLin (diagonal clock).mulVecLin (gradedMatrix M)
      (fun m i => E ((f i).coeff (v+m))) (fun m i s => (u i s).coeff (v+m)) w := by
  intro m hm
  funext i s
  simp only [list_finRange_sum,Finset.sum_apply,coeffStep_site,Pi.add_apply,Matrix.mulVecLin_apply]
  rw [eqn i s (v+m) (by omega),finsetSum_coeff]
  have hz (j : η) (r : ℕ) (hr : r<v) : (siteLift E (f j) s+siteMix B (u j) s).coeff r=0 := by
    simp [hf j r hr,hu _ _ r hr,Matrix.mulVec,dotProduct]
  have h0 (j : η) : (timeEval (clock s) (M i j)).coeff 0=0 := by
    simp [hM.1 i j]
  simp_rw [shifted_coeff_mul _ _ v m (h0 _) (hz _),coeff_add,timeEval_coeff,siteLift_coeff,siteMix_coeff]
  rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun g => ∑ j, ((M i j).coeff (g+1)).eval (clock s)*
    (E ((f j).coeff (v+(m-(g+1)))) s+B.mulVec (fun t => (u j t).coeff (v+(m-(g+1)))) s))]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact coefficient_site_expansion _ (g.val+1) (by have := hM.2 i j g.val; omega) _ _

/-- Coefficient-level transfer for the actual polynomial Jacobian equations,
including their common positive valuation. -/
theorem shifted_polynomial_solve (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (clock : ι→K) (B : Matrix ι ι K)
    (E : K[X] →ₗ[K] (ι→K)) (D : (ι→K) →ₗ[K] K[X])
    (N v w : ℕ)
    (circuit : ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
      D (matrixWord (diagonal clock) B bs (E G)) = modelWord primitive (fun P=>Polynomial.X*P) bs G)
    (f u : η→Bivar K) (a : η→ι→K[X])
    (hf : ∀ i r, r<v → (f i).coeff r=0)
    (hu : ∀ i r, r<v → (u i).coeff r=0)
    (ha : ∀ i s r, r<v → (a i s).coeff r=0)
    (hdeg : ∀ i m, m<v+w+1 → ((f i).coeff m).natDegree<N)
    (eqn : ∀ i, Agree (v+w+1) (u i)
      (∑ j, M i j*(f j+timeLift primitive (u j))))
    (eqsite : ∀ i s m, m<v+w+1 → (a i s).coeff m =
      (∑ j, timeEval (clock s) (M i j)*(siteLift E (f j) s+siteMix B (a j) s)).coeff m) :
    ∀ i m, m<v+w+1 → D (fun s => (a i s).coeff m)=(u i).coeff m := by
  intro i m hm
  by_cases h : m<v
  · simp only [ha _ _ _ h,hu _ _ h]
    exact map_zero D
  · have hm' : m-v≤w := by omega
    have he := graded_linear_solve (diagonal clock) B E D N w circuit
      (gradedMatrix M) (fun r i => (f i).coeff (v+r))
      (fun r i => (u i).coeff (v+r)) (fun r i s => (a i s).coeff (v+r))
      (fun r hr j => hdeg j (v+r) (by omega))
      (model_shifted_rec M hM f u v w hf hu eqn)
      (site_shifted_rec M hM clock B E f a v w hf ha eqsite) (m-v) hm' i
    simpa [show v+(m-v)=m by omega] using he

end Site

/-- The matrix used in the linear correction is the actual finite Jacobian. -/
theorem strict_step_jacobian (p : ℕ) (y : GradeTrees p→Bivar K)
    (hy : ∀ t, TimeGraded (y t)) :
    StrictGrade (fun i j => Polynomial.X*jacobian p y i j) := by
  exact ⟨fun i j => (jacobian_rhs_graded p y hy i j).1,
    fun i j g => (jacobian_rhs_graded p y hy i j).2 g⟩

theorem agree_sum {k : ℕ} {P Q : η→Bivar K} (h : ∀ i, Agree k (P i) (Q i)) :
    Agree k (∑ i, P i) (∑ i, Q i) := by
  intro m hm
  simp only [finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _ => h i m hm

/-- Passing from the integrated residual equation to the corresponding
equation for its derivative correction requires no inversion. -/
theorem correction_to_matrix (M : Matrix η η (Bivar K)) (f U : η→Bivar K)
    (k : ℕ)
    (h : ∀ i, Agree k (U i) (f i+timeLift primitive (∑ j, M i j*U j))) :
    ∀ i, Agree k (∑ j, M i j*U j)
      (∑ j, M i j*(f j+timeLift primitive (∑ a, M j a*U a))) := by
  intro i
  apply agree_sum
  intro j
  exact (agree_refl k (M i j)).mul (h j)


theorem step_jacobian_action (p : ℕ) (y U : FiniteRootedTree→Bivar K)
    (i : GradeTrees p) :
    letI := TreeCoordinate.finiteGrades p
    (∑ j : GradeTrees p, Polynomial.X*jacobian p (fun t => y t.val) i j*U j.val) =
      Polynomial.X*TreeCoordinate.differential y U i.val := by
  letI := TreeCoordinate.finiteGrades p
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  change Polynomial.X*((jacobian p (fun t => y t.val)).mulVec (fun j => U j.val) i)=_
  rw [jacobian_action,restrictedDifferential_extend]

theorem dense_model_matrix_equation [CharZero K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι→K) (hx : Set.InjOn x s) (hs : 0<s.card)
    (k : ℕ) (hk : k≤s.card) (hcut : s.card≤2*k+2)
    (y : FiniteRootedTree→Bivar K)
    (hgrade : ∀ t, TimeGraded (y t))
    (horder : ∀ t, Agree (k+1) (y t) (exactTrajectory t))
    (hzero : ∀ t, timeEval 0 (y t)=0) (p : ℕ) :
    letI := TreeCoordinate.finiteGrades p
    let M : Matrix (GradeTrees p) (GradeTrees p) (Bivar K) :=
      fun i j => Polynomial.X*jacobian p (fun t=> y t.val) i j
    let U : GradeTrees p→Bivar K := fun t=>exactTrajectory t.val-y t.val
    let f : GradeTrees p→Bivar K := fun t=>timeLift primitive
      (timeLift (interpolationOp s x) (Polynomial.X*TreeCoordinate.field y t.val)-
       timeLift derivative (y t.val))
    let u : GradeTrees p→Bivar K := fun i => ∑ j, M i j*U j
    ∀ i, Agree (s.card+1) (u i) (∑ j, M i j*(f j+timeLift primitive (u j))) := by
  letI := TreeCoordinate.finiteGrades p
  letI : DecidableEq (GradeTrees p) := Classical.decEq _
  dsimp only
  apply correction_to_matrix
  intro i
  rw [step_jacobian_action p y (fun t=>exactTrajectory t-y t) i]
  exact dense_correction_equation s x hx hs k hk hcut y hgrade horder hzero i.val

end
end RKResearch.Certified.Graded.DenseLift
