module
public import RKCert.ReviewedNative.Chronological.DenseProbe

@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift

open Polynomial RKResearch FiniteRootedTree Matrix Finset SquareCircuit
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section
variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι]

/-- Linear combination with scalar time-polynomial weights of already
computed step-polynomial stage slopes. -/
def weighted (b : ι→K[X]) (u : ι→K[X]) : Bivar K :=
  ∑ i, Polynomial.C (b i)*constTime (u i)

@[simp] theorem weighted_coeff (b : ι→K[X]) (u : ι→K[X]) (m : ℕ) :
    (weighted b u).coeff m=∑ i, (u i).coeff m • b i := by
  simp [weighted,finsetSum_coeff,coeff_C_mul,constTime,Algebra.smul_def,mul_comm]

theorem weighted_timeLift (L : K[X] →ₗ[K] K[X]) (b u : ι→K[X]) :
    timeLift L (weighted b u)=weighted (fun i=>L (b i)) u := by
  apply Polynomial.ext
  intro m
  simp [map_sum,map_smul]

theorem weighted_siteLift {q : ℕ} (E : K[X] →ₗ[K] (Fin q→K)) (b u : ι→K[X]) (s : Fin q) :
    siteLift E (weighted b u) s=∑ i, E (b i) s • u i := by
  apply Polynomial.ext
  intro m
  simp only [siteLift_coeff,weighted_coeff,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,finsetSum_coeff]
  simp [Algebra.smul_def,mul_comm]

theorem weighted_timeEval (x : K) (b u : ι→K[X]) :
    timeEval x (weighted b u)=∑ i, (b i).eval x • u i := by
  simp only [weighted,map_sum,map_mul,timeEval_constTime]
  apply Finset.sum_congr rfl
  intro i hi
  have h : timeEval x (Polynomial.C (b i) : Bivar K)=Polynomial.C ((b i).eval x) := by simp [timeEval]
  rw [h,Algebra.smul_def]
  rfl

theorem weighted_weight_sub (b c u : ι→K[X]) :
    weighted (fun i=>b i-c i) u=weighted b u-weighted c u := by
  apply Polynomial.ext
  intro m
  simp [smul_sub,Finset.sum_sub_distrib]

theorem weighted_value_sub (b u v : ι→K[X]) :
    weighted b (fun i=>u i-v i)=weighted b u-weighted b v := by
  apply Polynomial.ext
  intro m
  simp [sub_smul,Finset.sum_sub_distrib]

theorem weighted_sum_type {κ : Type*} [Fintype κ]
    (b u : ι→K[X]) (c v : κ→K[X]) :
    weighted (Sum.elim b c) (Sum.elim u v)=weighted b u+weighted c v := by
  simp [weighted,Fintype.sum_sum_type]

/-- A bank of formal stage slopes, evaluated using a fixed RK matrix. -/
def StageBank (A : Matrix ι ι K) (u : FiniteRootedTree→ι→K[X]) : Prop :=
  ∀ t i, u t i=Polynomial.X*TreeCoordinate.field
    (fun r=>∑ j, A i j • u r j) t

/-- Any bank satisfying the stage equations has exactly the Butcher
weight coefficients, even for an implicit matrix. -/
theorem stageBank_weight (A : Matrix ι ι K) (u : FiniteRootedTree→ι→K[X])
    (h : StageBank A u) (t : FiniteRootedTree) :
    ∀ i, u t i=monomial (t.order : ℕ) (Φ t A i) := by
  induction t with
  | leaf =>
    intro i
    rw [h]
    simp [TreeCoordinate.field,order,Φ,Polynomial.X]
  | butcherProduct t r ht hr =>
    intro i
    have hsum : ∑ j, A i j • u r j = monomial (r.order : ℕ) ((A.mulVec (Φ r A)) i) := by
      apply Polynomial.ext
      intro m
      simp only [finsetSum_coeff,hr]
      by_cases hm : m=(r.order : ℕ)
      · subst m
        simp [Algebra.smul_def,Matrix.mulVec,dotProduct]
      · simp [Algebra.smul_def,coeff_monomial,hm,Ne.symm hm]
    calc
      u (t ◂ r) i = u t i * (∑ j, A i j • u r j) := by
        rw [h (t ◂ r) i,TreeCoordinate.field,h t i]
        ring
      _ = _ := by rw [ht,hsum,monomial_mul_monomial]; rfl


/-- Appending a bank separated from the old bank by a zero upper block. -/
theorem stageBank_append {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (W : Matrix κ ι K) (B : Matrix κ κ K)
    (u : FiniteRootedTree→ι→K[X]) (v : FiniteRootedTree→κ→K[X])
    (hu : StageBank A u)
    (hv : ∀ t i, v t i=Polynomial.X*TreeCoordinate.field
      (fun r=>(∑ j, W i j • u r j)+(∑ j, B i j • v r j)) t) :
    StageBank (Matrix.fromBlocks A 0 W B) (fun t=>Sum.elim (u t) (v t)) := by
  intro t i
  cases i with
  | inl i =>
    simpa [Matrix.fromBlocks,Fintype.sum_sum_type] using hu t i
  | inr i =>
    simpa [Matrix.fromBlocks,Fintype.sum_sum_type] using hv t i

/-- The homogeneous stage bank is an actual solution of the universal
polynomial model for every matrix. -/
def canonicalBank (A : Matrix ι ι K) (t : FiniteRootedTree) (i : ι) : K[X] :=
  monomial (t.order : ℕ) (Φ t A i)

theorem canonicalBank_eq (A : Matrix ι ι K) : StageBank A (canonicalBank A) := by
  intro t
  induction t with
  | leaf => intro i; simp [canonicalBank,TreeCoordinate.field,Φ,order,Polynomial.X]
  | butcherProduct t r ht hr =>
    intro i
    have hsum : ∑ j, A i j • canonicalBank A r j =
        monomial (r.order : ℕ) ((A.mulVec (Φ r A)) i) := by
      apply Polynomial.ext
      intro m
      simp only [finsetSum_coeff,canonicalBank]
      by_cases hm : m=(r.order : ℕ)
      · subst m; simp [Algebra.smul_def,Matrix.mulVec,dotProduct]
      · simp [Algebra.smul_def,coeff_monomial,hm,Ne.symm hm]
    rw [TreeCoordinate.field,← mul_assoc,← ht,hsum,canonicalBank,canonicalBank,monomial_mul_monomial]
    rfl

theorem weighted_bank_homogeneous (A : Matrix ι ι K) (u : FiniteRootedTree→ι→K[X])
    (hu : StageBank A u) (b : ι→K[X]) (t : FiniteRootedTree) :
    weighted b (u t)=monomial (t.order : ℕ) (∑ i, Φ t A i • b i) := by
  apply Polynomial.ext
  intro m
  simp only [weighted_coeff,stageBank_weight A u hu t]
  by_cases hm : m=(t.order : ℕ)
  · subst m; simp
  · simp [coeff_monomial,hm,Ne.symm hm]


/-- Deterministic time truncation, requiring no extra interpolation
sites or coefficients outside the current field. -/
def timeCut (d : ℕ) : K[X] →ₗ[K] K[X] where
  toFun P := ∑ i∈range (d+1), monomial i (P.coeff i)
  map_add' P Q := by simp [coeff_add,map_add,Finset.sum_add_distrib]
  map_smul' a P := by simp [Algebra.smul_def,Finset.mul_sum]

theorem timeCut_coeff (d : ℕ) (P : K[X]) (m : ℕ) :
    (timeCut d P).coeff m=if m≤d then P.coeff m else 0 := by
  change (∑ i∈range (d+1), monomial i (P.coeff i)).coeff m=_
  rw [finsetSum_coeff]
  by_cases h : m≤d
  · rw [if_pos h,Finset.sum_eq_single m]
    · simp
    · intro b hb hbm; exact coeff_monomial_of_ne _ (Ne.symm hbm)
    · intro hm; exact (hm (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    apply coeff_monomial_of_ne
    have := Finset.mem_range.mp hb
    omega

theorem timeCut_degree (d : ℕ) (P : K[X]) : (timeCut d P).natDegree≤d := by
  change (∑ i∈range (d+1), monomial i (P.coeff i)).natDegree≤d
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem timeCut_exact (d : ℕ) (P : K[X]) (h : P.natDegree≤d) : timeCut d P=P := by
  apply Polynomial.ext
  intro m
  rw [timeCut_coeff]
  split
  · rfl
  · symm; apply coeff_eq_zero_of_natDegree_lt; omega

theorem timeCut_zero (d : ℕ) (P : K[X]) : (timeCut d P).eval 0=P.eval 0 := by
  rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,timeCut_coeff]
  simp

theorem timeCut_trajectory (d : ℕ) (t : FiniteRootedTree) (P : Bivar K)
    (h : Agree (d+1) P (exactTrajectory t)) :
    Agree (d+1) (timeLift (timeCut d) P) (exactTrajectory t) := by
  intro m hm
  rw [timeLift_coeff,h m hm]
  apply timeCut_exact
  unfold exactTrajectory
  by_cases he : m=(t.order : ℕ)
  · subst m
    rw [coeff_monomial_same]
    exact (natDegree_monomial_le _).trans (by omega)
  · rw [coeff_monomial_of_ne _ he]
    simp


section Lift
variable {m q : ℕ}

def interpolationWeights (x : Fin m→K) (j : Fin m) : K[X] :=
  Lagrange.basis Finset.univ x j

theorem interpolate_weighted (x : Fin m→K) (P : Bivar K) :
    timeLift (interpolationOp Finset.univ x) P =
      weighted (interpolationWeights x) (fun j=>timeEval (x j) P) := by
  apply Polynomial.ext
  intro r
  simp [interpolationOp,interpolationWeights,Lagrange.interpolate_apply,Algebra.smul_def]

/-- Encoding the integrated residual then using the chronological
site primitive requires only known scalar row operations. -/
theorem siteMix_weighted (B : Matrix (Fin q) (Fin q) K)
    (x : Fin q→K) (b u : ι→K[X]) (s : Fin q) :
    siteMix B (fun r=>timeEval (x r) (weighted b u)) s =
      ∑ j, (∑ r, B s r*(b j).eval (x r)) • u j := by
  simp only [siteMix,weighted_timeEval,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp [Finset.sum_smul,mul_comm]

theorem siteLift_sub (E : K[X] →ₗ[K] (Fin q→K)) (P Q : Bivar K) (s : Fin q) :
    siteLift E (P-Q) s=siteLift E P s-siteLift E Q s := by
  apply Polynomial.ext
  intro m
  simp [map_sub]

theorem siteMix_sub (B : Matrix (Fin q) (Fin q) K) (u v : Fin q→K[X]) (s : Fin q) :
    siteMix B (fun r=>u r-v r) s=siteMix B u s-siteMix B v s := by
  simp [siteMix,smul_sub,Finset.sum_sub_distrib]

theorem siteDecode_sub (D : (Fin q→K) →ₗ[K] K[X]) (u v : Fin q→K[X]) :
    siteDecode D (fun r=>u r-v r)=siteDecode D u-siteDecode D v := by
  apply Polynomial.ext
  intro m
  simp only [siteDecode_coeff,coeff_sub]
  exact map_sub D _ _

theorem siteDecode_weighted (D : (Fin q→K) →ₗ[K] K[X]) (x : Fin q→K)
    (b u : ι→K[X]) :
    siteDecode D (fun r=>timeEval (x r) (weighted b u)) =
      weighted (fun j=>D (fun r=>(b j).eval (x r))) u := by
  apply Polynomial.ext
  intro m
  simp only [siteDecode_coeff,timeEval_coeff,weighted_coeff,map_sum,map_smul]
  have h : (fun r => (∑ x, (u x).coeff m • b x).eval (x r)) =
      ∑ j, (u j).coeff m • (fun r=>(b j).eval (x r)) := by
    funext r
    simp [Algebra.smul_def,eval_finsetSum,mul_comm]
  rw [h,map_sum]
  simp [map_smul]

def denseAppendMatrix (A : Matrix ι ι K) (b : ι→K[X]) (x : Fin m→K)
    (clock : Fin q→K) (E : K[X] →ₗ[K] (Fin q→K))
    (B : Matrix (Fin q) (Fin q) K) :
    Matrix ((ι⊕Fin m)⊕Fin q) ((ι⊕Fin m)⊕Fin q) K :=
  Matrix.fromBlocks
    (Matrix.fromBlocks A 0 (fun j i=>(b i).eval (x j)) 0) 0
    (fun r=>Sum.elim
      (fun i=>(b i).eval (clock r)-E (b i) r)
      (fun j=>E (primitive (interpolationWeights x j)) r-
        ∑ z, B r z*(interpolationWeights x j).eval (clock z))) B

def denseAppendWeights (x : Fin m→K) (clock : Fin q→K)
    (D : (Fin q→K) →ₗ[K] K[X]) : ((ι⊕Fin m)⊕Fin q)→K[X] :=
  Sum.elim (Sum.elim 0
    (fun j=>timeCut m (primitive (interpolationWeights x j -
      D (fun r=>(interpolationWeights x j).eval (clock r))))))
    (fun r=>timeCut m (primitive (D (Pi.single r 1))))

theorem denseAppendWeights_degree (x : Fin m→K) (clock : Fin q→K)
    (D : (Fin q→K) →ₗ[K] K[X]) (i : (ι⊕Fin m)⊕Fin q) :
    ((denseAppendWeights x clock D) i).natDegree≤m := by
  cases i with
  | inl i =>
    cases i with
    | inl i => simp [denseAppendWeights]
    | inr i => exact timeCut_degree _ _
  | inr i => exact timeCut_degree _ _

theorem denseAppendWeights_zero (x : Fin m→K) (clock : Fin q→K)
    (D : (Fin q→K) →ₗ[K] K[X]) (i : (ι⊕Fin m)⊕Fin q) :
    ((denseAppendWeights x clock D) i).eval 0=0 := by
  cases i with
  | inl i =>
    cases i with
    | inl i => simp [denseAppendWeights]
    | inr i => simp [denseAppendWeights,timeCut_coeff,← coeff_zero_eq_eval_zero]
  | inr i => simp [denseAppendWeights,timeCut_coeff,← coeff_zero_eq_eval_zero]

set_option maxHeartbeats 2000000 in
/-- All evaluations used by the dense correction are the slopes of
one block-appended RK matrix; all correction coefficients are common
scalar polynomial output weights, independent of the tree. -/
theorem denseAppend_realization [CharZero K] (A : Matrix ι ι K)
    (u : FiniteRootedTree→ι→K[X]) (hu : StageBank A u)
    (b : ι→K[X]) (x : Fin m→K) (clock : Fin q→K)
    (E : K[X] →ₗ[K] (Fin q→K)) (B : Matrix (Fin q) (Fin q) K)
    (hB : ∀ i j, i≤j → B i j=0)
    (D : (Fin q→K) →ₗ[K] K[X])
    (hzero : ∀ t, timeEval 0 (weighted b (u t))=0) :
    let y := fun t=>weighted b (u t)
    let S := fun t=>timeLift (interpolationOp Finset.univ x) (Polynomial.X*TreeCoordinate.field y t)
    let f := fun t=>timeLift primitive (S t-timeLift derivative (y t))
    let a := fun t r=>actualProbes clock E B y S f r t
    ∃ U : FiniteRootedTree→((ι⊕Fin m)⊕Fin q)→K[X],
      StageBank (denseAppendMatrix A b x clock E B) U ∧
      ∀ t, weighted (denseAppendWeights x clock D) (U t) =
        timeLift (timeCut m) (y t+f t+timeLift primitive (siteDecode D (a t))) := by
  let y := fun t=>weighted b (u t)
  let S := fun t=>timeLift (interpolationOp Finset.univ x) (Polynomial.X*TreeCoordinate.field y t)
  let f := fun t=>timeLift primitive (S t-timeLift derivative (y t))
  let a := fun t r=>actualProbes clock E B y S f r t
  let v := fun t j=>Polynomial.X*TreeCoordinate.field (fun r=>timeEval (x j) (y r)) t
  let P := fun t r=>a t r+timeEval (clock r) (S t)
  let L := interpolationWeights x
  have hS (t : FiniteRootedTree) : S t=weighted L (v t) := by
    unfold S L
    rw [interpolate_weighted]
    congr 1
    funext j
    rw [timeEval_step,timeEval_field]
  have hf (t : FiniteRootedTree) : f t=weighted (fun j=>primitive (L j)) (v t)-weighted b (u t) := by
    unfold f
    rw [timeLift_sub,timePrimitive_derivative _ (hzero t),hS,weighted_timeLift]
  have ha (t : FiniteRootedTree) : a t=fun r=>P t r-timeEval (clock r) (S t) := by
    funext r; simp [P]
  have hV : StageBank (Matrix.fromBlocks A 0 (fun j i=>(b i).eval (x j)) 0)
      (fun t=>Sum.elim (u t) (v t)) := by
    apply stageBank_append A _ _ u v hu
    intro t j
    simp only [v,Matrix.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,y,weighted_timeEval]
  have eqn := actualProbes_equation clock E B hB y S f
  refine ⟨fun t=>Sum.elim (Sum.elim (u t) (v t)) (P t),?_,?_⟩
  · unfold denseAppendMatrix
    apply stageBank_append _ _ B _ P hV
    intro t r
    have he : a t r=Polynomial.X*TreeCoordinate.field
        ((fun u=>timeEval (clock r) (y u)) + probePerturbation E B f a r) t -
        timeEval (clock r) (S t) := eqn t r
    have hP : P t r=Polynomial.X*TreeCoordinate.field
        ((fun u=>timeEval (clock r) (y u)) + probePerturbation E B f a r) t := by
      unfold P
      rw [he,sub_add_cancel]
    rw [hP]
    congr 1
    apply congrArg (fun z : FiniteRootedTree→K[X] => TreeCoordinate.field z t)
    funext t'
    simp only [Pi.add_apply,probePerturbation,hf,siteLift_sub,weighted_siteLift]
    rw [ha t',siteMix_sub]
    rw [hS t',siteMix_weighted]
    simp only [y,weighted_timeEval,siteMix,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sub_smul,Finset.sum_sub_distrib,L]
    ring
  · change ∀ t, weighted (denseAppendWeights x clock D)
        (Sum.elim (Sum.elim (u t) (v t)) (P t)) =
        timeLift (timeCut m) (y t+f t+timeLift primitive (siteDecode D (a t)))
    intro t
    simp only [denseAppendWeights,weighted_sum_type]
    have hz : weighted (0 : ι→K[X]) (u t)=0 := by simp [weighted]
    rw [hz,zero_add]
    have hdecode : siteDecode D (a t)=
        weighted (fun r=>D (Pi.single r 1)) (P t) -
        weighted (fun j=>D (fun r=>(L j).eval (clock r))) (v t) := by
      rw [ha t,siteDecode_sub]
      simp only [hS,siteDecode_weighted]
      rfl
    rw [hf,hdecode,timeLift_sub,weighted_timeLift,weighted_timeLift]
    have hbalance : y t+(weighted (fun j=>primitive (L j)) (v t)-weighted b (u t))+
        (weighted (fun r=>primitive (D (Pi.single r 1))) (P t)-
        weighted (fun j=>primitive (D (fun r=>(L j).eval (clock r)))) (v t)) =
        weighted (fun j=>primitive (L j - D (fun r=>(L j).eval (clock r)))) (v t)+
        weighted (fun r=>primitive (D (Pi.single r 1))) (P t) := by
      simp only [map_sub,weighted_weight_sub,y]
      ring
    rw [hbalance,timeLift_add,weighted_timeLift,weighted_timeLift]

/-- A dense order condition is the ordinary tree weight identity as a
polynomial in normalized time, rather than only at time one. -/
def DenseOrder (k : ℕ) (A : Matrix ι ι K) (b : ι→K[X]) : Prop :=
  ∀ t : FiniteRootedTree, t.order≤k → (∑ i, Φ t A i • b i)=TreeCoordinate.exactCurve t

theorem denseOrder_agree (k : ℕ) (A : Matrix ι ι K) (b : ι→K[X])
    (h : DenseOrder k A b) (u : FiniteRootedTree→ι→K[X]) (hu : StageBank A u) :
    ∀ t, Agree (k+1) (weighted b (u t)) (exactTrajectory t) := by
  intro t
  rw [weighted_bank_homogeneous A u hu,exactTrajectory]
  by_cases ht : t.order≤k
  · rw [h t ht]; exact agree_refl _ _
  · intro m hm
    have hn : m≠(t.order : ℕ) := by omega
    simp [coeff_monomial,Ne.symm hn]

theorem weighted_degree (d : ℕ) (b u : ι→K[X]) (h : ∀ i, (b i).natDegree≤d) (m : ℕ) :
    ((weighted b u).coeff m).natDegree≤d := by
  rw [weighted_coeff]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [Algebra.smul_def]
  have hc : (Polynomial.C ((u i).coeff m)).natDegree≤0 := by simp
  simpa using natDegree_mul_le_of_le hc (h i)

theorem denseOrder_hasOrder [CharZero K] (k : ℕ) (A : Matrix ι ι K) (b : ι→K[X])
    (h : DenseOrder k A b) : HasOrder k A (fun i=>(b i).eval 1) := by
  apply (TreeCoordinate.hasOrder_iff_endpoint k A _).mpr
  intro t ht
  have he := congrArg (Polynomial.eval 1) (h t ht)
  simp only [eval_finsetSum,Algebra.smul_def,eval_mul,eval_C] at he
  simp only [dotProduct,TreeCoordinate.field_stage]
  simpa [mul_comm] using he

set_option maxHeartbeats 2000000 in
/-- The complete dense-order lift. It appends exactly m interpolation
stages and q circuit sites to the existing bank. -/
theorem denseAppend_order [CharZero K] (A : Matrix ι ι K) (b : ι→K[X])
    (k : ℕ) (hk : k+1≤m) (hcut : m≤2*k+2) (horder : DenseOrder k A b)
    (hdegree : ∀ i, (b i).natDegree≤k) (hzero : ∀ i, (b i).eval 0=0)
    (x : Fin m→K) (hx : Function.Injective x) (clock : Fin q→K)
    (E : K[X] →ₗ[K] (Fin q→K)) (B : Matrix (Fin q) (Fin q) K)
    (hB : ∀ i j, i≤j → B i j=0)
    (D : (Fin q→K) →ₗ[K] K[X])
    (circuit : ∀ G : K[X], G.natDegree<m+1 → ∀ bs : List Bool, bs.length<m-(k+1) →
      D (matrixWord (diagonal clock) B bs (E G)) = modelWord primitive (fun P=>Polynomial.X*P) bs G) :
    DenseOrder m (denseAppendMatrix A b x clock E B) (denseAppendWeights x clock D) := by
  let u := canonicalBank A
  have hu : StageBank A u := canonicalBank_eq A
  let y := fun t=>weighted b (u t)
  have hyO : ∀ t, Agree (k+1) (y t) (exactTrajectory t) := denseOrder_agree k A b horder u hu
  have hyD : ∀ t r, ((y t).coeff r).natDegree≤k := fun t r=>weighted_degree k b (u t) hdegree r
  have hyG : ∀ t, TimeGraded (y t) := fun t=>predictor_graded (y t) k t (hyD t) (hyO t)
  have hyZ : ∀ t, timeEval 0 (y t)=0 := by
    intro t
    simp [y,weighted_timeEval,hzero]
  have hs : 0<(Finset.univ : Finset (Fin m)).card := by simp; omega
  have hc : ∀ G : K[X], G.natDegree<(Finset.univ : Finset (Fin m)).card+1 →
      ∀ bs : List Bool, bs.length<(Finset.univ : Finset (Fin m)).card-(k+1) →
      D (matrixWord (diagonal clock) B bs (E G)) = modelWord primitive (fun P=>Polynomial.X*P) bs G := by
    simpa using circuit
  have hnew := dense_probe_correction Finset.univ x hx.injOn hs k
    (by simpa using hk) (by simpa using hcut) y hyG
    (fun t r=>(hyD t r).trans (by simp; omega)) hyO hyZ clock E B hB D hc m
  obtain ⟨U,hU,hUeq⟩ := denseAppend_realization A u hu b x clock E B hB D hyZ
  intro t ht
  have h : Agree (m+1) (weighted (denseAppendWeights x clock D) (U t)) (exactTrajectory t) := by
    rw [hUeq]
    apply timeCut_trajectory
    simpa [y] using hnew (⟨t,ht⟩ : GradeTrees m)
  rw [weighted_bank_homogeneous _ U hU,exactTrajectory] at h
  have he := h (t.order : ℕ) (by omega)
  simpa using he


end Lift


end
end RKResearch.Certified.Graded.DenseLift
