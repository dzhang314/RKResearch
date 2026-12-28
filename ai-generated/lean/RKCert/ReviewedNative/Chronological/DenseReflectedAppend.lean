module
public import RKCert.ReviewedNative.Chronological.DenseEndpointWeights
@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift
open Polynomial RKResearch FiniteRootedTree Matrix SquareCircuit
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def reverseMatrix {s : ℕ} (A : Matrix (Fin s) (Fin s) K) : Matrix (Fin s) (Fin s) K :=
  fun i j=> A j.rev i.rev

theorem reverseMatrix_erk {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (h : ERK A) :
    ERK (reverseMatrix A) := by
  intro i j hij
  exact h (Fin.rev_le_rev.mpr hij)

def reverseClock {s : ℕ} (A : Matrix (Fin s) (Fin s) K) : Fin s→K :=
  fun i=>1-(A.mulVec 1) i.rev

def reverseEncode {s : ℕ} (b : Fin s→K[X]) : K[X] →ₗ[K] (Fin s→K) :=
  adjointEncode (fun i=>b i.rev)

theorem reverseEncode_siteLift {s : ℕ} (b : Fin s→K[X]) (P : Bivar K) (i : Fin s) :
    siteLift (reverseEncode b) P i.rev=siteLift (adjointEncode b) P i := by
  apply Polynomial.ext
  intro m
  simp [reverseEncode,adjointEncode]

theorem reverseMatrix_siteMix {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (r : Fin s→K[X]) (i : Fin s) :
    siteMix (reverseMatrix A) r i.rev=siteMix A.transpose (fun j=>r j.rev) i := by
  unfold siteMix
  rw [Fintype.sum_equiv Fin.revPerm (fun j=>reverseMatrix A i.rev j • r j)
    (fun j=>A.transpose i j • r j.rev)]
  intro j
  simp [reverseMatrix,Fin.revPerm]

theorem reverse_sum {s : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin s→R) :
    (∑ j : Fin s,f j.rev)=∑ j,f j := by
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun j=>rfl)

/-- A scalar constant polynomial decodes the sum of the reverse
probe slopes, and its primitive has endpoint value one. -/
def sumDecode {s : ℕ} : (Fin s→K) →ₗ[K] K[X] where
  toFun q := Polynomial.C (∑ i,q i)
  map_add' q r := by simp [Finset.sum_add_distrib]
  map_smul' a q := by simp [Algebra.smul_def,Finset.mul_sum]

theorem sumDecode_primitive {s : ℕ} (q : Fin s→K[X]) :
    timeLift primitive (siteDecode sumDecode q)=weighted (fun _=>X) q := by
  apply Polynomial.ext
  intro m
  rw [timeLift_coeff,siteDecode_coeff,weighted_coeff]
  change primitive (Polynomial.C (∑ i,(q i).coeff m)) = _
  have h (a : K) : primitive (Polynomial.C a) = a•(X : K[X]) := by
    rw [← monomial_zero_left,primitive_monomial]
    simpa using (smul_X_eq_monomial (n:=1) (a:=a)).symm
  rw [h,Finset.sum_smul]

theorem sumDecode_endpoint {s : ℕ} (q : Fin s→K[X]) :
    timeEval 1 (timeLift primitive (siteDecode sumDecode q))=∑ i,q i := by
  rw [sumDecode_primitive,weighted_timeEval]
  simp

theorem timeDerivative_primitive (P : Bivar K) :
    timeLift derivative (timeLift primitive P)=P := by
  apply Polynomial.ext
  intro m
  simp [derivative_primitive]

theorem exactTrajectory_zero (t : FiniteRootedTree) :
    timeEval 0 (exactTrajectory (K:=K) t)=0 := by
  simp [timeEval,exactTrajectory,TreeCoordinate.exactCurve,eval_monomial,
    Nat.ne_of_gt t.order.pos]

set_option maxHeartbeats 2000000 in
/-- Actual nonlinear reverse probes deliver the endpoint correction
from a dense forward predictor and a separate dense tableau. -/
theorem reflected_probe_correction {p k l s : ℕ}
    (hk : k+1≤p) (hcut : p≤2*k+2) (hkl : p≤k+l+1) (hlp : l≤p)
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K[X]) (hb : ValidDense l A b)
    (x : Fin p→K) (hx : Function.Injective x)
    (y : FiniteRootedTree→Bivar K)
    (hgrade : ∀ t, TimeGraded (y t))
    (horder : ∀ t, Agree (k+1) (y t) (exactTrajectory t))
    (hzero : ∀ t, timeEval 0 (y t)=0) :
    let S := fun t=>timeLift (interpolationOp Finset.univ x) (Polynomial.X*TreeCoordinate.field y t)
    let f := fun t=>timeLift primitive (S t-timeLift derivative (y t))
    let a := fun t i=>actualProbes (reverseClock A) (reverseEncode b) (reverseMatrix A) y S f i t
    ∀ t : GradeTrees p, Agree (p+1)
      (timeEval 1 (y t.val+f t.val)+∑ i,a t.val i) (timeEval 1 (exactTrajectory t.val)) := by
  letI := TreeCoordinate.finiteGrades p
  letI : DecidableEq (GradeTrees p) := Classical.decEq _
  let S := fun t=>timeLift (interpolationOp Finset.univ x) (Polynomial.X*TreeCoordinate.field y t)
  let f := fun t=>timeLift primitive (S t-timeLift derivative (y t))
  let a := fun t i=>actualProbes (reverseClock A) (reverseEncode b) (reverseMatrix A) y S f i t
  let U : GradeTrees p→Bivar K := fun t=>exactTrajectory t.val-y t.val
  let F : GradeTrees p→Bivar K := fun t=>S t.val-timeLift derivative (y t.val)
  let M : Matrix (GradeTrees p) (GradeTrees p) (Bivar K) :=
    fun i j=>Polynomial.X*jacobian p (fun t=>y t.val) i j
  have hp : 0<p := by omega
  have hS : ∀ t, Agree (p+1) (S t) (Polynomial.X*TreeCoordinate.field y t) := by
    intro t
    simpa [S] using interpolation_rhs_agree Finset.univ x hx.injOn (TreeCoordinate.field y t)
      (graded_field y hgrade t) (by simpa using hp)
  have hf : ∀ t, Agree (k+1) (f t) 0 := by
    intro t
    simpa [f,S] using interpolated_residual_valuation Finset.univ x hx.injOn
      (by simpa using hp) k (by simpa using show k≤p by omega) y hgrade horder t
  have hU : ∀ i, Agree (k+1) (U i) 0 := by
    intro i
    simpa [U] using (horder i.val).symm.sub (agree_refl (k+1) (y i.val))
  have h0 : ∀ i, timeEval 0 (U i)=0 := by
    intro i
    simp [U,exactTrajectory_zero,hzero]
  have hM : StrictGrade M := strict_step_jacobian p _ (fun t=>hgrade t.val)
  have hF : ∀ i, Agree (p+1) (timeLift derivative (U i)) (F i+∑ j,M i j*U j) := by
    intro i
    have H := dense_correction_equation Finset.univ x hx.injOn (by simpa using hp)
      k (by simpa using show k≤p by omega) (by simpa using hcut) y hgrade horder hzero i.val
    have H' := H.timeLift derivative
    have e : (∑ j,M i j*U j)=Polynomial.X*TreeCoordinate.differential y (fun t=>exactTrajectory t-y t) i.val :=
      step_jacobian_action p y (fun t=>exactTrajectory t-y t) i
    rw [e]
    simpa [U,F,S,timeLift_add,timeDerivative_primitive] using H'
  have hB : ∀ i j, i≤j → reverseMatrix A i j=0 := by
    intro i j h; exact reverseMatrix_erk A hb.1 h
  have eqsite := actualProbes_equation (reverseClock A) (reverseEncode b) (reverseMatrix A) hB y S f
  have hsite := probe_matrix_equation (reverseClock A) (reverseEncode b) (reverseMatrix A) hB
    y S f a (k+1) (p+1) (by omega) (by omega) hf hS eqsite p
  let r : GradeTrees p→Fin s→K[X] := fun i j=>a i.val j.rev
  have hr : ∀ i j, Agree (p+1) (r i j) (∑ z,timeEval (1-(A.mulVec 1) j) (M i z)*
      (siteLift (adjointEncode b) (timeLift primitive (F z)) j+siteMix A.transpose (r z) j)) := by
    intro i j
    have H := hsite i j.rev
    simpa [r,reverseClock,reverseEncode_siteLift,reverseMatrix_siteMix,F,f,M] using H
  change ∀ t : GradeTrees p, Agree (p+1)
    (timeEval 1 (y t.val+f t.val)+∑ i,a t.val i) (timeEval 1 (exactTrajectory t.val))
  intro t
  let v : GradeTrees p→K := Pi.single t 1
  let q : GradeTrees p→Fin s→K[X] := fun i j=>
    linearSite (fun i j=>timeReflect (M j i)) (A.mulVec 1) A v (p+1) (i,j)
  have hq : ∀ i j, Agree (p+1) (q i j) (∑ z,timeEval (1-(A.mulVec 1) j) (M z i)*
      (Polynomial.C (v z)+siteMix A (q z) j)) := by
    intro i j
    have H := linearSite_equation (fun i j=>timeReflect (M j i)) (reflected_strictGrade M hM)
      (A.mulVec 1) A v (p+1) (i,j)
    simpa [q,linearSiteOp,timeReflect_eval] using H
  have H := endpoint_probe_pairing (p+1) (k+1) l A b hb.2.1 hb.2.2.2 M hM U F v q r
    (by omega) (by omega) hU h0 hF hq hr
  have H' : Agree (p+1) (timeEval 1 (U t)) (timeIntegral (F t)+∑ i,r t i) := by
    have hv (i : GradeTrees p) : Polynomial.C (v i) = if t=i then 1 else 0 := by
      by_cases he : t=i
      · subst i; simp [v]
      · simp [v,Pi.single_eq_of_ne (Ne.symm he),he]
    simpa [hv,Finset.sum_ite_eq'] using H
  have H'' := H'.symm.add (agree_refl (p+1) (timeEval 1 (y t.val)))
  simp only [U,F,timeIntegral,r,map_sub,reverse_sum] at H''
  rw [sub_add_cancel] at H''
  convert H'' using 1
  simp [f,map_add]
  ring


set_option maxHeartbeats 2000000 in
/-- A dense predictor, p interpolation stages and a reversed dense
linear tableau give an ordinary order-p ERK method. This is the
endpoint construction: the second dense tableau needs only order l,
not order p. -/
theorem reflectedAppend_order {p k l s r : ℕ}
    (hk : k+1≤p) (hcut : p≤2*k+2) (hkl : p≤k+l+1) (hlp : l≤p)
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K[X]) (hb : ValidDense k A b)
    (L : Matrix (Fin r) (Fin r) K) (w : Fin r→K[X]) (hw : ValidDense l L w) :
    ∃ A' : Matrix (Fin (s+p+r)) (Fin (s+p+r)) K,
      ∃ b' : Fin (s+p+r)→K, ERK A' ∧ HasOrder p A' b' := by
  let x : Fin p→K := fun j=>j.val
  have hx : Function.Injective x := by
    intro i j h
    apply Fin.ext
    change (i.val : K)=(j.val : K) at h
    exact_mod_cast h
  let u := canonicalBank A
  have hu := canonicalBank_eq A
  let y := fun t=>weighted b (u t)
  have horder : ∀ t, Agree (k+1) (y t) (exactTrajectory t) := denseOrder_agree k A b hb.2.1 u hu
  have hdegree (t : FiniteRootedTree) (m : ℕ) : ((y t).coeff m).natDegree≤k :=
    weighted_degree k b (u t) hb.2.2.1 m
  have hgrade (t : FiniteRootedTree) : TimeGraded (y t) :=
    predictor_graded _ k t (hdegree t) (horder t)
  have hzero (t : FiniteRootedTree) : timeEval 0 (y t)=0 := by
    simp [y,weighted_timeEval,hb.2.2.2]
  let S := fun t=>timeLift (interpolationOp Finset.univ x) (Polynomial.X*TreeCoordinate.field y t)
  let f := fun t=>timeLift primitive (S t-timeLift derivative (y t))
  let clock := reverseClock L
  let E := reverseEncode w
  let B := reverseMatrix L
  let a := fun t i=>actualProbes clock E B y S f i t
  have hB : ∀ i j, i≤j → B i j=0 := by
    intro i j hij
    exact reverseMatrix_erk L hw.1 hij
  have hcor := reflected_probe_correction hk hcut hkl hlp L w hw x hx y hgrade horder hzero
  obtain ⟨P,hP,hreal⟩ := denseAppend_realization A u hu b x clock E B hB sumDecode hzero
  let A0 := denseAppendMatrix A b x clock E B
  let b0 : ((Fin s⊕Fin p)⊕Fin r)→K[X] := denseAppendWeights x clock sumDecode
  let e := denseFinEquiv s p r
  refine ⟨A0.submatrix e.symm e.symm,(fun j=>(b0 (e.symm j)).eval 1),
    denseAppend_erk A hb.1 b x clock E B (reverseMatrix_erk L hw.1),?_⟩
  apply (TreeCoordinate.hasOrder_iff_endpoint p _ _).mpr
  intro t ht
  have H : Agree (p+1) (timeEval 1 (weighted b0 (P t))) (timeEval 1 (exactTrajectory t)) := by
    have hY : y t+f t=timeLift primitive (S t) := by
      unfold f
      rw [timeLift_sub,timePrimitive_derivative _ (hzero t)]
      ring
    have hD (m : ℕ) : (((y t+f t+timeLift primitive (siteDecode sumDecode (a t))).coeff m)).natDegree≤p := by
      rw [hY,sumDecode_primitive,coeff_add]
      apply natDegree_add_le_of_degree_le
      · rw [timeLift_coeff]
        have h := interpolation_degree Finset.univ x hx.injOn
          (Polynomial.X*TreeCoordinate.field y t) m
        have h' : ((S t).coeff m).natDegree≤p-1 := by simpa [S] using h
        exact (primitive_natDegree_le h').trans (by omega)
      · exact weighted_degree p _ _ (by intro i; simp; omega) m
    have hCut : timeLift (timeCut p) (y t+f t+timeLift primitive (siteDecode sumDecode (a t)))=
        y t+f t+timeLift primitive (siteDecode sumDecode (a t)) := by
      apply Polynomial.ext
      intro m
      rw [timeLift_coeff,timeCut_exact _ _ (hD m)]
    have H := hreal t
    change weighted b0 (P t)=timeLift (timeCut p)
      (y t+f t+timeLift primitive (siteDecode sumDecode (a t))) at H
    rw [H,hCut,map_add,sumDecode_endpoint]
    exact hcor ⟨t,ht⟩
  have hm := H (t.order : ℕ) (by omega)
  rw [weighted_bank_homogeneous _ _ hP,exactTrajectory,timeEval_coeff,timeEval_coeff,
    coeff_monomial_same,coeff_monomial_same] at hm
  simp only [dotProduct]
  simp_rw [TreeCoordinate.field_stage]
  rw [pull_weight]
  have he : (∑ i, (b0 (e.symm i)).eval 1 * (Φ t A0) (e.symm i)) =
      ∑ i, (b0 i).eval 1 * (Φ t A0) i := by
    exact Fintype.sum_equiv e.symm _ _ (fun i=>rfl)
  change (∑ i, (b0 (e.symm i)).eval 1 * (Φ t A0) (e.symm i)) = _
  rw [he]
  simpa [eval_finsetSum,Algebra.smul_def,eval_mul,eval_C,mul_comm] using hm


/-- Exact all-order recursive budget for the reflected construction.
Two dense half-order programs suffice, plus p interpolation stages. -/
def sharpCost (p : ℕ) : ℕ :=
  denseCost (p/2)+p+denseCost (p-p/2-1)

theorem exists_erk_sharpCost_of_provider {F : Type*} [Field F] [CharZero F]
    (provider : FinCircuitProvider F) (p : ℕ) :
    ∃ A : Matrix (Fin (sharpCost p)) (Fin (sharpCost p)) F,
      ∃ b, ERK A ∧ HasOrder p A b := by
  by_cases hp : p=0
  · subst p
    have hc : sharpCost 0=0 := by simp [sharpCost,denseCost]
    refine ⟨0,0,?_,?_⟩
    · intro i j h
      omega
    · intro t ht
      have := t.order.pos
      omega
  · obtain ⟨A,b,hb⟩ := exists_validDense_cost_of_provider provider (p/2)
    obtain ⟨L,w,hw⟩ := exists_validDense_cost_of_provider provider (p-p/2-1)
    exact reflectedAppend_order (p:=p) (k:=p/2) (l:=p-p/2-1)
      (by omega) (by omega) (by omega) (by omega) A b hb L w hw

theorem exists_erk_sharpCost_ivt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ivt : PolynomialIVT F) (p : ℕ) :
    ∃ A : Matrix (Fin (sharpCost p)) (Fin (sharpCost p)) F,
      ∃ b, ERK A ∧ HasOrder p A b :=
  exists_erk_sharpCost_of_provider (exists_fin_circuit_ivt ivt) p

theorem exists_erk_sharpCost (p : ℕ) :
    ∃ A : Matrix (Fin (sharpCost p)) (Fin (sharpCost p)) ℝ,
      ∃ b, ERK A ∧ HasOrder p A b := exists_erk_sharpCost_ivt real_polynomialIVT p

end
end RKResearch.Certified.Graded.DenseLift
