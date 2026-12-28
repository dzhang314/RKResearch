module
public import RKCert.ReviewedNative.Chronological.DenseAdjoint
@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift
open Polynomial RKResearch FiniteRootedTree Matrix SquareCircuit
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A clock multiplication attaches a leaf; an integration extends
the tree. Thus a word acting on one is represented by a caterpillar. -/
def wordTree : List Bool → FiniteRootedTree → FiniteRootedTree
  | [],t => t
  | b::bs,t => wordTree bs (if b then t ◂ leaf else leaf ◂ t)

theorem wordTree_order (bs : List Bool) (t : FiniteRootedTree) :
    ((wordTree bs t).order : ℕ)=(t.order : ℕ)+bs.length := by
  induction bs generalizing t with
  | nil => simp [wordTree]
  | cons b bs ih =>
    rw [wordTree,ih]
    cases b <;> simp [order,PNat.add_coe] <;> omega

theorem wordTree_matrix (A : Matrix ι ι K) (bs : List Bool) (t : FiniteRootedTree) :
    matrixWord (diagonal (A.mulVec 1)) A bs (Φ t A)=Φ (wordTree bs t) A := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    rw [matrixWord,wordTree]
    cases b
    · simpa [Φ] using ih (leaf ◂ t)
    · have h : (diagonal (A.mulVec 1)).mulVec (Φ t A)=Φ (t ◂ leaf) A := by
        funext i
        simp [Φ,Matrix.mulVec_diagonal,mul_comm]
      simp only [ite_true,h,ih]

theorem wordTree_model (bs : List Bool) (t : FiniteRootedTree) :
    modelWord primitive (fun P : K[X]=>X*P) bs
      (TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) t)=
      TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) (wordTree bs t) := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    rw [modelWord,wordTree]
    cases b
    · have h : primitive (TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) t)=
          TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) (leaf ◂ t) := by
        rw [TreeCoordinate.exactCurve_integral,TreeCoordinate.field,TreeCoordinate.field]
        simp
      simp only [Bool.false_eq_true,ite_false,h,ih]
    · have h : X*TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) t=
          TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) (t ◂ leaf) := by
        rw [TreeCoordinate.field]
        have he : TreeCoordinate.exactCurve (K:=K) leaf=X := by
          simp [TreeCoordinate.exactCurve,monomial_one_one_eq_X]
        rw [he,mul_comm]
      simp only [ite_true,h,ih]

/-- Differentiate the dense output weights to decode the slope rather
than the integrated solution. -/
def denseSlopeDecode (b : ι→K[X]) : (ι→K) →ₗ[K] K[X] where
  toFun v := ∑ i,v i • derivative (b i)
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp [smul_smul,Finset.smul_sum]

def constantEncode : K[X] →ₗ[K] (ι→K) := LinearMap.pi (fun _=>Polynomial.leval 0)

theorem denseSlope_tree (k : ℕ) (A : Matrix ι ι K) (b : ι→K[X])
    (h : DenseOrder k A b) (t : FiniteRootedTree) (ht : t.order≤k) :
    denseSlopeDecode b (Φ t A)=TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) t := by
  have H := congrArg (fun P : K[X]=>derivative P) (h t ht)
  rw [← TreeCoordinate.exactCurve_integral t,derivative_primitive] at H
  simpa [denseSlopeDecode,map_sum,map_smul] using H

theorem matrixWord_smul (X B : Matrix ι ι K) (bs : List Bool) (a : K) (v : ι→K) :
    matrixWord X B bs (a•v)=a•matrixWord X B bs v := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih => rw [matrixWord,matrixWord,Matrix.mulVec_smul,ih]

theorem modelWord_smul (bs : List Bool) (a : K) (P : K[X]) :
    modelWord primitive (fun P : K[X]=>X*P) bs (a•P)=
      a•modelWord primitive (fun P : K[X]=>X*P) bs P := by
  induction bs generalizing P with
  | nil => rfl
  | cons b bs ih =>
    rw [modelWord,modelWord]
    cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,map_smul,mul_smul_comm,ih]

/-- A dense RK method supplies exactly the circuit needed for a
homogeneous strictly graded linear system with constant initial data.
Only input polynomials of degree zero are required. -/
theorem denseSlope_circuit (k : ℕ) (A : Matrix ι ι K) (b : ι→K[X])
    (h : DenseOrder k A b) (G : K[X]) (hG : G.natDegree<1)
    (bs : List Bool) (hbs : bs.length<k) :
    denseSlopeDecode b (matrixWord (diagonal (A.mulVec 1)) A bs (constantEncode G))=
      modelWord primitive (fun P=>X*P) bs G := by
  have HG : G=C (G.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
  let t := (FiniteRootedTree.leaf)
  have hT : ((wordTree bs t).order : ℕ)≤k := by rw [wordTree_order]; simp [t,order]; omega
  have hM := wordTree_matrix A bs t
  have hP := wordTree_model (K:=K) bs t
  have hC : constantEncode (C (G.coeff 0) : K[X]) = (G.coeff 0) • (1 : ι→K) := by
    funext i; simp [constantEncode]
  have hC' : (C (G.coeff 0) : K[X])=(G.coeff 0) • (1 : K[X]) := by simp [Algebra.smul_def]
  conv_lhs => rw [HG,hC,matrixWord_smul,map_smul]
  conv_rhs => rw [HG,hC',modelWord_smul]
  congr 1
  change denseSlopeDecode b (matrixWord (diagonal (A.mulVec 1)) A bs (Φ t A)) =
    modelWord primitive (fun P=>X*P) bs (TreeCoordinate.field (TreeCoordinate.exactCurve (K:=K)) t)
  rw [hM,denseSlope_tree k A b h _ hT,← hP]

/-- Multiplication by a strict step-grade coefficient gains a step
order in any coefficientwise comparison. -/
theorem strict_mul_agree {R : Type*} [CommRing R] {P U V : R[X]} {k : ℕ}
    (hP : P.coeff 0=0) (h : Agree k U V) : Agree (k+1) (P*U) (P*V) := by
  have h0 : Agree 1 P 0 := by
    intro m hm
    have hm' : m=0 := by omega
    simpa [hm'] using hP
  have h1 : Agree k (U-V) 0 := by
    have H := h.sub (agree_refl k V)
    simpa using H
  have H := agree_zero_mul h0 h1
  rw [mul_sub,show 1+k=k+1 by omega] at H
  intro m hm
  have hm' := H m hm
  simpa [coeff_sub,sub_eq_zero] using hm'

/-- A finite Picard iteration of a step-order-improving operator
satisfies its fixed point equation through the corresponding order. -/
theorem picard_agree {R : Type*} [CommRing R] {η : Type*} (F : (η→R[X])→(η→R[X]))
    (hF : ∀ k (U V : η→R[X]), (∀ i, Agree k (U i) (V i)) →
      ∀ i, Agree (k+1) (F U i) (F V i)) (n : ℕ) (u : η→R[X]) :
    ∀ i, Agree n ((F^[n]) u i) (F ((F^[n]) u) i) := by
  induction n with
  | zero =>
    intro i m hm
    omega
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact hF n _ _ ih

variable {η : Type*} [Fintype η] [DecidableEq η]

def linearSlopeOp (M : Matrix η η (Bivar K)) (v : η→K) (u : η→Bivar K) : η→Bivar K :=
  fun i=>∑ j,M i j*(Polynomial.C (Polynomial.C (v j))+timeLift primitive (u j))

theorem linearSlope_contract (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (v : η→K) (k : ℕ) (u z : η→Bivar K) (h : ∀ i, Agree k (u i) (z i)) :
    ∀ i, Agree (k+1) (linearSlopeOp M v u i) (linearSlopeOp M v z i) := by
  intro i
  apply agree_sum
  intro j
  exact strict_mul_agree (hM.1 i j) ((agree_refl k _).add ((h j).timeLift primitive))

/-- The model slope can be computed by finitely many Picard iterations;
no analytic existence or convergence theorem enters. -/
def linearSlope (M : Matrix η η (Bivar K)) (v : η→K) (k : ℕ) : η→Bivar K :=
  (linearSlopeOp M v)^[k] 0

theorem linearSlope_equation (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (v : η→K) (k : ℕ) :
    ∀ i, Agree k (linearSlope M v k i) (linearSlopeOp M v (linearSlope M v k) i) :=
  picard_agree _ (linearSlope_contract M hM v) _ 0

/-- The corresponding iteration at the RK sites. The finite
iteration can use any number of grades; explicitness is not needed
for this formal step-polynomial solve. -/
def linearSiteOp (M : Matrix η η (Bivar K)) (clock : ι→K)
    (A : Matrix ι ι K) (v : η→K) (q : η×ι→K[X]) : η×ι→K[X] :=
  fun is => ∑ j,timeEval (clock is.2) (M is.1 j)*
    (Polynomial.C (v j)+siteMix A (fun t=>q (j,t)) is.2)

theorem linearSite_contract (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (clock : ι→K) (A : Matrix ι ι K) (v : η→K) (k : ℕ)
    (q r : η×ι→K[X]) (h : ∀ is, Agree k (q is) (r is)) :
    ∀ is, Agree (k+1) (linearSiteOp M clock A v q is) (linearSiteOp M clock A v r is) := by
  intro is
  intro m hm
  simp only [linearSiteOp,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  apply strict_mul_agree (P:=timeEval (clock is.2) (M is.1 j))
  · simp [hM.1]
  · intro n hn
    simp only [coeff_add,siteMix_coeff,Matrix.mulVec,dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [h (j,t) n hn]
  · exact hm

def linearSite (M : Matrix η η (Bivar K)) (clock : ι→K)
    (A : Matrix ι ι K) (v : η→K) (k : ℕ) : η×ι→K[X] :=
  (linearSiteOp M clock A v)^[k] 0

theorem linearSite_equation (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (clock : ι→K) (A : Matrix ι ι K) (v : η→K) (k : ℕ) :
    ∀ is, Agree k (linearSite M clock A v k is)
      (linearSiteOp M clock A v (linearSite M clock A v k) is) :=
  picard_agree _ (linearSite_contract M hM clock A v) _ 0


theorem constantEncode_lift (v : K) (s : ι) :
    siteLift constantEncode (Polynomial.C (Polynomial.C v) : Bivar K) s=Polynomial.C v := by
  apply Polynomial.ext
  intro m
  by_cases hm : m=0 <;> simp [siteLift_coeff,constantEncode,coeff_C,hm]

theorem denseSlope_coeff (b : ι→K[X]) (q : ι→K[X]) (m : ℕ) :
    (timeLift derivative (weighted b q)).coeff m=
      denseSlopeDecode b (fun i=>(q i).coeff m) := by
  rw [weighted_timeLift,weighted_coeff]
  rfl

theorem denseLinear_origin (b : ι→K[X]) (q : η→ι→K[X]) (v : η→K)
    (hz : ∀ i, (b i).eval 0=0) (j : η) :
    timeEval 0 (Polynomial.C (Polynomial.C (v j))+weighted b (q j))=Polynomial.C (v j) := by
  rw [map_add,weighted_timeEval]
  simp [hz,timeEval]

set_option maxHeartbeats 2000000 in
/-- Dense order transfers to every homogeneous linear system whose
coefficient matrix satisfies strict time grading. The dense RK tableau
itself is the linear program; no separate asymptotic construction is
required. -/
theorem denseLinear_order (k : ℕ) (A : Matrix ι ι K) (b : ι→K[X])
    (h : DenseOrder k A b) (hz : ∀ i, (b i).eval 0=0)
    (M : Matrix η η (Bivar K)) (hM : StrictGrade M) (v : η→K)
    (q : η→ι→K[X])
    (hq : ∀ i s, Agree (k+1) (q i s) (∑ j,timeEval ((A.mulVec 1) s) (M i j)*
      (Polynomial.C (v j)+siteMix A (q j) s))) :
    let V := fun i=>Polynomial.C (Polynomial.C (v i))+weighted b (q i)
    ∀ i, Agree (k+1) (timeLift derivative (V i)) (∑ j,M i j*V j) := by
  dsimp only
  let u := linearSlope M v (k+1)
  have hu := linearSlope_equation M hM v (k+1)
  have hD := shifted_polynomial_solve M hM (A.mulVec 1) A constantEncode
    (denseSlopeDecode b) 1 0 k (denseSlope_circuit k A b h)
    (fun i=>Polynomial.C (Polynomial.C (v i))) u q
    (by omega) (by omega) (by omega)
    (by intro i m hm; by_cases he : m=0 <;> simp [coeff_C,he])
    (by simpa [linearSlopeOp,u] using hu) (by
      intro i s m hm
      simpa only [constantEncode_lift,Nat.zero_add] using hq i s m (by omega : m<k+1))
  let V := fun i=>Polynomial.C (Polynomial.C (v i))+weighted b (q i)
  have hDerivative (i : η) : Agree (k+1) (timeLift derivative (V i)) (u i) := by
    intro m hm
    change (timeLift derivative (Polynomial.C (Polynomial.C (v i))+weighted b (q i))).coeff m = _
    rw [timeLift_add,coeff_add,timeLift_coeff]
    -- The constant initial value has zero time derivative.
    have hc : derivative ((Polynomial.C (Polynomial.C (v i)) : Bivar K).coeff m)=0 := by
      by_cases he : m=0 <;> simp [coeff_C,he]
    rw [hc,zero_add,denseSlope_coeff]
    exact hD i m (by omega)
  have hIntegral (i : η) : Agree (k+1) (weighted b (q i)) (timeLift primitive (u i)) := by
    have HD : Agree (k+1) (timeLift derivative (weighted b (q i))) (u i) := by
      intro m hm
      rw [denseSlope_coeff]
      exact hD i m (by omega)
    have H := HD.timeLift primitive
    rw [timePrimitive_derivative _ (by simp [weighted_timeEval,hz])] at H
    exact H
  -- Reconstruct the solution from the decoded slope and its origin.
  intro i
  apply (hDerivative i).trans
  apply (hu i).trans
  apply agree_sum
  intro j
  exact (agree_refl _ _).mul ((agree_refl _ _).add (hIntegral j).symm)


theorem reflected_strictGrade (M : Matrix η η (Bivar K)) (hM : StrictGrade M) :
    StrictGrade (fun i j=>timeReflect (M j i)) := by
  constructor
  · intro i j
    rw [timeReflect_coeff,hM.1]
    simp
  · intro i j g
    exact timeReflect_grade _ _ _ (hM.2 j i g)

/-- A dense tableau at grade l, applied as a forward-time reflected
adjoint program, suffices for the endpoint of an error with valuation
a when the target cutoff is at most a+l+1. -/
theorem reflected_dense_endpoint (k a l : ℕ)
    (A : Matrix ι ι K) (b : ι→K[X]) (hl : DenseOrder l A b)
    (hz : ∀ i, (b i).eval 0=0)
    (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (U F : η→Bivar K) (v : η→K) (q : η→ι→K[X])
    (hk : k≤a+l+1) (hU : ∀ i, Agree a (U i) 0)
    (h0 : ∀ i, timeEval 0 (U i)=0)
    (hF : ∀ i, Agree k (timeLift derivative (U i)) (F i+∑ j,M i j*U j))
    (hq : ∀ i s, Agree (l+1) (q i s) (∑ j,timeEval ((A.mulVec 1) s) (timeReflect (M j i))*
      (Polynomial.C (v j)+siteMix A (q j) s))) :
    Agree k (∑ i,Polynomial.C (v i)*timeEval 1 (U i))
      (timeEval 1 (timeLift primitive (∑ i,timeReflect
        (Polynomial.C (Polynomial.C (v i))+weighted b (q i))*F i))) := by
  let V := fun i=>Polynomial.C (Polynomial.C (v i))+weighted b (q i)
  have hV := denseLinear_order l A b hl hz (fun i j=>timeReflect (M j i))
    (reflected_strictGrade M hM) v q hq
  have H := reflected_endpoint k a (l+1) M U V F (fun i=>Polynomial.C (v i))
    (by omega) hU h0 hF hV (denseLinear_origin b q v hz)
  exact H


end
end RKResearch.Certified.Graded.DenseLift
