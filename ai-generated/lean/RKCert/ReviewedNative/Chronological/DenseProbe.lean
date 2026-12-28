module

public import RKCert.ReviewedNative.Chronological.GradedBridge

@[expose] public section

namespace RKResearch.Certified.Graded.DenseLift

open Polynomial RKResearch FiniteRootedTree Matrix Finset SquareCircuit
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section

variable {K : Type*} [Field K]

theorem timeEval_agree (x : K) {m : ℕ} {P Q : Bivar K} (h : Agree m P Q) :
    Agree m (timeEval x P) (timeEval x Q) := by
  intro r hr
  simp [h r hr]

theorem timeEval_differential (x : K) (y z : FiniteRootedTree→Bivar K) (t : FiniteRootedTree) :
    timeEval x (TreeCoordinate.differential y z t)=
      TreeCoordinate.differential (fun u=>timeEval x (y u)) (fun u=>timeEval x (z u)) t := by
  induction t with
  | leaf => simp [TreeCoordinate.differential]
  | butcherProduct t u ht hu => simp [TreeCoordinate.differential,ht,timeEval_field]

def constTime : K[X] →+* Bivar K := Polynomial.mapRingHom Polynomial.C

@[simp] theorem timeEval_constTime (x : K) (P : K[X]) : timeEval x (constTime P)=P := by
  apply Polynomial.ext
  intro m
  simp [timeEval,constTime]

/-- The actual site-linear Jacobian action, allowing an arbitrary site
direction, is the specialization of the bivariate Jacobian. -/
theorem site_jacobian_action (p : ℕ) (x : K) (y : FiniteRootedTree→Bivar K)
    (z : FiniteRootedTree→K[X]) (i : GradeTrees p) :
    letI := TreeCoordinate.finiteGrades p
    (∑ j : GradeTrees p, timeEval x (Polynomial.X*jacobian p (fun t => y t.val) i j)*z j.val) =
      Polynomial.X*TreeCoordinate.differential (fun t=>timeEval x (y t)) z i.val := by
  letI := TreeCoordinate.finiteGrades p
  have h := congrArg (timeEval x) (step_jacobian_action p y (fun t=>constTime (z t)) i)
  have hx : timeEval x (Polynomial.X : Bivar K)=Polynomial.X := by simp [timeEval]
  simpa [map_sum,map_mul,hx,timeEval_differential] using h

section Probe
variable {n : ℕ}

def probePerturbation (E : K[X] →ₗ[K] (Fin n→K)) (B : Matrix (Fin n) (Fin n) K)
    (f : FiniteRootedTree→Bivar K) (a : FiniteRootedTree→Fin n→K[X])
    (s : Fin n) (t : FiniteRootedTree) : K[X] :=
  siteLift E (f t) s+siteMix B (a t) s

/-- Each nonlinear probe uses only earlier probe slopes because the
circuit primitive is strictly lower triangular. -/
def ProbeEquation (clock : Fin n→K) (E : K[X] →ₗ[K] (Fin n→K))
    (B : Matrix (Fin n) (Fin n) K)
    (y S f : FiniteRootedTree→Bivar K) (a : FiniteRootedTree→Fin n→K[X]) : Prop :=
  ∀ t s, a t s = Polynomial.X*TreeCoordinate.field
    ((fun u=>timeEval (clock s) (y u)) + probePerturbation E B f a s) t -
      timeEval (clock s) (S t)

theorem probe_perturbation_valuation (E : K[X] →ₗ[K] (Fin n→K))
    (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j, i≤j → B i j=0)
    (f : FiniteRootedTree→Bivar K) (a : FiniteRootedTree→Fin n→K[X])
    (v : ℕ) (hf : ∀ t, Agree v (f t) 0)
    (s : Fin n) (ha : ∀ r<s, ∀ t, Agree v (a t r) 0) :
    ∀ t, Agree v (probePerturbation E B f a s t) 0 := by
  intro t m hm
  unfold probePerturbation
  simp only [coeff_add,siteLift_coeff,siteMix_coeff,coeff_zero]
  have he := hf t m hm
  rw [coeff_zero] at he
  rw [he,map_zero,Pi.zero_apply,zero_add]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro r hr
  change B s r * (a t r).coeff m = 0
  by_cases h : r<s
  · have h' := ha r h t m hm
    rw [coeff_zero] at h'
    rw [h',mul_zero]
  · rw [hB s r (le_of_not_gt h),zero_mul]

theorem probe_valuation (clock : Fin n→K) (E : K[X] →ₗ[K] (Fin n→K))
    (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j, i≤j → B i j=0)
    (y S f : FiniteRootedTree→Bivar K) (a : FiniteRootedTree→Fin n→K[X])
    (v : ℕ) (hf : ∀ t, Agree v (f t) 0)
    (hS : ∀ t, Agree v (S t) (Polynomial.X*TreeCoordinate.field y t))
    (eqn : ProbeEquation clock E B y S f a) :
    ∀ s t, Agree v (a t s) 0 := by
  have step : ∀ s : Fin n, (∀ r<s, ∀ t, Agree v (a t r) 0) → ∀ t, Agree v (a t s) 0 := by
    intro s ih t
    have hz := probe_perturbation_valuation E B hB f a v hf s ih
    have hfield := agree_field (k:=v) (y:=(fun u=>timeEval (clock s) (y u)) + probePerturbation E B f a s)
      (z:=fun u=>timeEval (clock s) (y u)) (fun t=>by
        simpa using (agree_refl v (timeEval (clock s) (y t))).add (hz t)) t
    have hstep := (agree_step hfield).mono (Nat.le_succ v)
    have hS' := timeEval_agree (clock s) (hS t)
    rw [timeEval_step,timeEval_field] at hS'
    have h := hstep.sub hS'
    rw [sub_self] at h
    rw [eqn t s]
    exact h
  have all : ∀ k, ∀ s : Fin n, s.val=k → ∀ t, Agree v (a t s) 0 := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    intro s hs
    apply step s
    intro r hr
    have hr' : r.val<s.val := hr
    exact ih r.val (by omega) r rfl
  exact fun s=>all s.val s rfl

/-- Strict causality defines the actual nonlinear probe array, not only
a solution of its linearized equations. -/
def actualProbes (clock : Fin n→K) (E : K[X] →ₗ[K] (Fin n→K))
    (B : Matrix (Fin n) (Fin n) K) (y S f : FiniteRootedTree→Bivar K)
    (s : Fin n) (t : FiniteRootedTree) : K[X] :=
  Polynomial.X*TreeCoordinate.field
    (fun u=> timeEval (clock s) (y u) + (siteLift E (f u) s +
      ∑ r : Fin n, if h : r<s then B s r • actualProbes clock E B y S f r u else 0)) t -
    timeEval (clock s) (S t)
termination_by s.val
decreasing_by exact h

theorem actualProbes_equation (clock : Fin n→K) (E : K[X] →ₗ[K] (Fin n→K))
    (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j, i≤j → B i j=0)
    (y S f : FiniteRootedTree→Bivar K) :
    ProbeEquation clock E B y S f (fun t s=>actualProbes clock E B y S f s t) := by
  intro t s
  change actualProbes clock E B y S f s t = _
  conv_lhs => rw [actualProbes]
  apply congrArg (fun q : K[X] => Polynomial.X*q-timeEval (clock s) (S t))
  apply congrArg (fun q : FiniteRootedTree→K[X] => TreeCoordinate.field q t)
  funext u
  simp only [Pi.add_apply,probePerturbation,siteMix]
  congr 2
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : r<s
  · simp [h]
  · simp [h,hB s r (le_of_not_gt h)]

/-- Under the valuation established by strict causality, the actual
nonlinear probes satisfy the linearized matrix recurrence to the
full target cutoff. -/
theorem probe_matrix_equation (clock : Fin n→K) (E : K[X] →ₗ[K] (Fin n→K))
    (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j, i≤j → B i j=0)
    (y S f : FiniteRootedTree→Bivar K) (a : FiniteRootedTree→Fin n→K[X])
    (v cut : ℕ) (hv : v≤cut) (hc : cut≤2*v+1) (hf : ∀ t, Agree v (f t) 0)
    (hS : ∀ t, Agree cut (S t) (Polynomial.X*TreeCoordinate.field y t))
    (eqn : ProbeEquation clock E B y S f a) (p : ℕ) :
    letI := TreeCoordinate.finiteGrades p
    ∀ (i : GradeTrees p) s, Agree cut (a i.val s)
      (∑ j : GradeTrees p, timeEval (clock s)
        (Polynomial.X*jacobian p (fun t=> y t.val) i j)*
        (siteLift E (f j.val) s+siteMix B (a j.val) s)) := by
  letI := TreeCoordinate.finiteGrades p
  intro i s
  have ha := probe_valuation clock E B hB y S f a v hf (fun t=>(hS t).mono hv) eqn
  have hz := probe_perturbation_valuation E B hB f a v hf s (fun r _=>ha r)
  change Agree cut (a i.val s) (∑ j : GradeTrees p, timeEval (clock s)
    (Polynomial.X*jacobian p (fun t=>y t.val) i j)*probePerturbation E B f a s j.val)
  rw [site_jacobian_action,eqn i.val s]
  have h := (rhs_taylor (fun t=>timeEval (clock s) (y t)) _ v hz i.val).mono hc
  have he := timeEval_agree (clock s) (hS i.val)
  rw [timeEval_step,timeEval_field] at he
  have h' := h.sub he
  convert h' using 1
  ring


/-- The scalar decoding map acts separately on each step coefficient. -/
def siteDecode (D : (Fin n→K) →ₗ[K] K[X]) (u : Fin n→K[X]) : Bivar K :=
  ∑ s, Polynomial.C (D (Pi.single s 1))*constTime (u s)

@[simp] theorem siteDecode_coeff (D : (Fin n→K) →ₗ[K] K[X]) (u : Fin n→K[X]) (m : ℕ) :
    (siteDecode D u).coeff m=D (fun s => (u s).coeff m) := by
  have h : (fun s => (u s).coeff m) = ∑ s : Fin n, (u s).coeff m • Pi.single s 1 := by
    funext r
    rw [Finset.sum_apply,Finset.sum_eq_single r]
    · simp
    · intro b hb hbr; simp [Pi.single_eq_of_ne (Ne.symm hbr)]
    · simp
  rw [siteDecode,finsetSum_coeff,h,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul]
  simp [constTime,Algebra.smul_def,mul_comm]

end Probe

theorem integrated_residual_degree {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι→K) (hx : Set.InjOn x s) (hs : 0<s.card) (y P : Bivar K)
    (hy : ∀ m, (y.coeff m).natDegree≤s.card) (m : ℕ) :
    ((timeLift primitive (timeLift (interpolationOp s x) P-timeLift derivative y)).coeff m).natDegree
      ≤s.card := by
  simp only [timeLift_coeff,coeff_sub]
  have h := interpolationOp_degree s x hx (P.coeff m)
  have hd := (natDegree_derivative_le (y.coeff m)).trans (Nat.sub_le_sub_right (hy m) 1)
  have hm := natDegree_sub_le_of_le h hd
  have hn : (interpolationOp s x (P.coeff m) - derivative (y.coeff m)).natDegree≤s.card-1 := by
    simpa using hm
  exact (primitive_natDegree_le hn).trans (by omega)

section Dense
variable {ι : Type*}
variable [DecidableEq ι]

set_option maxHeartbeats 2000000 in
theorem dense_probe_correction [CharZero K] {q : ℕ}
    (s : Finset ι) (x : ι→K) (hx : Set.InjOn x s) (hs : 0<s.card)
    (k : ℕ) (hk : k+1≤s.card) (hcut : s.card≤2*k+2)
    (y : FiniteRootedTree→Bivar K)
    (hgrade : ∀ t, TimeGraded (y t))
    (hdegree : ∀ t m, ((y t).coeff m).natDegree≤s.card)
    (horder : ∀ t, Agree (k+1) (y t) (exactTrajectory t))
    (hzero : ∀ t, timeEval 0 (y t)=0)
    (clock : Fin q→K) (E : K[X] →ₗ[K] (Fin q→K))
    (B : Matrix (Fin q) (Fin q) K) (hB : ∀ i j, i≤j → B i j=0)
    (D : (Fin q→K) →ₗ[K] K[X])
    (circuit : ∀ G : K[X], G.natDegree<s.card+1 → ∀ bs : List Bool,
      bs.length<s.card-(k+1) →
      D (matrixWord (diagonal clock) B bs (E G)) = modelWord primitive (fun P=>Polynomial.X*P) bs G)
    (p : ℕ) :
    let S := fun t=>timeLift (interpolationOp s x) (Polynomial.X*TreeCoordinate.field y t)
    let f := fun t=>timeLift primitive (S t-timeLift derivative (y t))
    let a := fun t i=>actualProbes clock E B y S f i t
    ∀ t : GradeTrees p, Agree (s.card+1)
      (y t.val+f t.val+timeLift primitive (siteDecode D (a t.val))) (exactTrajectory t.val) := by
  letI := TreeCoordinate.finiteGrades p
  letI : DecidableEq (GradeTrees p) := Classical.decEq _
  let v := k+1
  let w := s.card-v
  have hvw : v+w=s.card := by dsimp [v,w]; omega
  let S := fun t=>timeLift (interpolationOp s x) (Polynomial.X*TreeCoordinate.field y t)
  let f := fun t=>timeLift primitive (S t-timeLift derivative (y t))
  let a := fun t i=>actualProbes clock E B y S f i t
  let U : GradeTrees p→Bivar K := fun t=>exactTrajectory t.val-y t.val
  let M : Matrix (GradeTrees p) (GradeTrees p) (Bivar K) :=
    fun i j=>Polynomial.X*jacobian p (fun t=>y t.val) i j
  let u : GradeTrees p→Bivar K := fun i=>∑ j, M i j*U j
  have hS : ∀ t, Agree (s.card+1) (S t) (Polynomial.X*TreeCoordinate.field y t) :=
    fun t=>interpolation_rhs_agree s x hx _ (graded_field y hgrade t) hs
  have hf : ∀ t, Agree v (f t) 0 :=
    fun t=>interpolated_residual_valuation s x hx hs k (by omega) y hgrade horder t
  have hU : ∀ t, Agree v (U t) 0 := by
    intro t
    simpa [U,v] using (horder t.val).symm.sub (agree_refl (k+1) (y t.val))
  have hu : ∀ i, Agree v (u i) 0 := by
    intro i
    have h := agree_sum (k:=v) (P:=fun j=>M i j*U j) (Q:=fun j=>M i j*0)
      (fun j=>(agree_refl v (M i j)).mul (hU j))
    simpa [u] using h
  have eqsite := actualProbes_equation clock E B hB y S f
  have ha := probe_valuation clock E B hB y S f a v hf (fun t=>(hS t).mono (by dsimp [v]; omega)) eqsite
  have hmodel : ∀ i, Agree (s.card+1) (u i)
      (∑ j, M i j*(f j.val+timeLift primitive (u j))) :=
    dense_model_matrix_equation s x hx hs k (by omega) hcut y hgrade horder hzero p
  have hsite := probe_matrix_equation clock E B hB y S f a v (s.card+1)
    (by dsimp [v]; omega) (by dsimp [v]; omega) hf hS eqsite p
  have htrans := shifted_polynomial_solve M (strict_step_jacobian p _ (fun t=>hgrade t.val))
    clock B E D (s.card+1) v w circuit (fun t=>f t.val) u (fun t=>a t.val)
    (fun i r hr => by simpa using hf i.val r hr)
    (fun i r hr => by simpa using hu i r hr)
    (fun i j r hr => by simpa using ha j i.val r hr)
    (fun i m _ => (integrated_residual_degree s x hx hs (y i.val)
      (Polynomial.X*TreeCoordinate.field y i.val) (hdegree i.val) m).trans_lt (Nat.lt_succ_self _))
    (by simpa only [hvw] using hmodel)
    (fun i j m hm => hsite i j m (by omega))
  change ∀ t : GradeTrees p, Agree (s.card+1) (y t.val+f t.val+timeLift primitive (siteDecode D (a t.val))) (exactTrajectory t.val)
  intro t
  have hD : Agree (s.card+1) (siteDecode D (a t.val)) (u t) := by
    intro m hm
    rw [siteDecode_coeff]
    exact htrans t m (by omega)
  have hCorr := dense_correction_equation s x hx hs k (by omega) hcut y hgrade horder hzero t.val
  have hEq : Agree (s.card+1) (U t) (f t.val+timeLift primitive (u t)) := by
    unfold u M U
    rw [step_jacobian_action p y (fun t=>exactTrajectory t-y t) t]
    exact hCorr
  have h' := (agree_refl (s.card+1) (f t.val)).add (hD.timeLift primitive)
  have hh := (agree_refl (s.card+1) (y t.val)).add (h'.trans hEq.symm)
  convert hh using 1
  · ring
  · simp [U]

end Dense


end
end RKResearch.Certified.Graded.DenseLift
