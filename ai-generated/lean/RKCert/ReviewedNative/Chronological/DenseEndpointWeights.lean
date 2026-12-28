module
public import RKCert.ReviewedNative.Chronological.DenseLinear
public import RKCert.ReviewedNative.Chronological.DenseTranspose
@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift
open Polynomial Matrix SquareCircuit
open scoped Polynomial Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def timeIntegral (P : Bivar K) : K[X] := timeEval 1 (timeLift primitive P)

theorem timeIntegral_sum {ι : Type*} [Fintype ι] (P : ι→Bivar K) :
    timeIntegral (∑ i,P i)=∑ i,timeIntegral (P i) := by
  simp [timeIntegral,timeLift_sum,map_sum]

theorem timeIntegral_add (P Q : Bivar K) :
    timeIntegral (P+Q)=timeIntegral P+timeIntegral Q := by
  simp [timeIntegral,timeLift_add]

theorem timeLift_constTime_mul (L : K[X] →ₗ[K] K[X]) (q : K[X]) (P : Bivar K) :
    timeLift L (constTime q*P)=constTime q*timeLift L P := by
  apply Polynomial.ext
  intro m
  simp only [timeLift_coeff,coeff_mul,constTime,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : ((Polynomial.mapRingHom Polynomial.C) q).coeff i.1=Polynomial.C (q.coeff i.1) := by simp
  rw [h]
  simpa [Algebra.smul_def] using L.map_smul (q.coeff i.1) (P.coeff i.2)

theorem timeIntegral_constTime_mul (q : K[X]) (P : Bivar K) :
    timeIntegral (constTime q*P)=q*timeIntegral P := by
  simp [timeIntegral,timeLift_constTime_mul,map_mul]

/-- Integral against a reflected scalar polynomial output weight. -/
def integralWeight (b : K[X]) : K[X] →ₗ[K] K :=
  (Polynomial.leval 1).comp (primitive.comp (LinearMap.mulLeft K (reflectOp b)))

/-- The encoder acts on the integrated forward residual, matching
the interface of the nonlinear probe construction. -/
def adjointEncode {ι : Type*} (b : ι→K[X]) : K[X] →ₗ[K] (ι→K) :=
  LinearMap.pi (fun s=>(integralWeight (b s)).comp derivative)

theorem encode_residual {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι→K[X]) (F : Bivar K) (s : ι) :
    siteLift (adjointEncode b) (timeLift primitive F) s=
      timeIntegral (Polynomial.C (reflectOp (b s))*F) := by
  apply Polynomial.ext
  intro m
  simp only [siteLift_coeff,timeLift_coeff,adjointEncode,LinearMap.pi_apply,LinearMap.comp_apply,
    derivative_primitive,timeIntegral,timeEval_coeff,coeff_C_mul]
  rfl

theorem timeReflect_const (v : K) :
    timeReflect (Polynomial.C (Polynomial.C v) : Bivar K)=Polynomial.C (Polynomial.C v) := by
  apply Polynomial.ext
  intro m
  by_cases h : m=0 <;> simp [timeReflect_coeff,coeff_C,h]

theorem timeIntegral_reflected_weighted {ι : Type*} [Fintype ι] [DecidableEq ι] (b q : ι→K[X])
    (F : Bivar K) (v : K) :
    timeIntegral (timeReflect (Polynomial.C (Polynomial.C v)+weighted b q)*F)=
      Polynomial.C v*timeIntegral F+∑ s,q s*siteLift (adjointEncode b) (timeLift primitive F) s := by
  have hW : timeReflect (weighted b q)=weighted (fun s=>reflectOp (b s)) q := weighted_timeLift _ _ _
  have hA : timeReflect (Polynomial.C (Polynomial.C v)+weighted b q)=
      timeReflect (Polynomial.C (Polynomial.C v))+timeReflect (weighted b q) := timeLift_add _ _ _
  rw [hA,hW,timeReflect_const,add_mul,timeIntegral_add]
  have H : (Polynomial.C (Polynomial.C v) : Bivar K)=constTime (Polynomial.C v) := by
    simp [constTime]
  rw [H,timeIntegral_constTime_mul]
  congr 1
  simp only [weighted,Finset.sum_mul,timeIntegral_sum,encode_residual]
  apply Finset.sum_congr rfl
  intro s hs
  rw [show Polynomial.C (reflectOp (b s))*constTime (q s)*F =
      constTime (q s)*(Polynomial.C (reflectOp (b s))*F) by ring,
      timeIntegral_constTime_mul]

variable {η ι : Type*} [Fintype η] [DecidableEq η] [Fintype ι] [DecidableEq ι]

/-- The endpoint correction is the sum of the unweighted integrated
residual and the transposed probe slopes. The entire calculation is
in the original state coordinates; the adjoint variables can be
eliminated by the discrete transposition identity. -/
theorem endpoint_probe_pairing (k a l : ℕ)
    (A : Matrix ι ι K) (b : ι→K[X]) (hl : DenseOrder l A b)
    (hz : ∀ s, (b s).eval 0=0)
    (M : Matrix η η (Bivar K)) (hM : StrictGrade M)
    (U F : η→Bivar K) (v : η→K) (q r : η→ι→K[X])
    (hk : k≤a+l+1) (hlk : l+1≤k)
    (hU : ∀ i, Agree a (U i) 0) (h0 : ∀ i, timeEval 0 (U i)=0)
    (hF : ∀ i, Agree k (timeLift derivative (U i)) (F i+∑ j,M i j*U j))
    (hq : ∀ i s, Agree k (q i s) (∑ j,timeEval (1-(A.mulVec 1) s) (M j i)*
      (Polynomial.C (v j)+siteMix A (q j) s)))
    (hr : ∀ i s, Agree k (r i s) (∑ j,timeEval (1-(A.mulVec 1) s) (M i j)*
      (siteLift (adjointEncode b) (timeLift primitive (F j)) s+siteMix A.transpose (r j) s))) :
    Agree k (∑ i,Polynomial.C (v i)*timeEval 1 (U i))
      (∑ i,Polynomial.C (v i)*(timeIntegral (F i)+∑ s,r i s)) := by
  have hq' : ∀ i s, Agree (l+1) (q i s) (∑ j,timeEval ((A.mulVec 1) s) (timeReflect (M j i))*
        (Polynomial.C (v j)+siteMix A (q j) s)) := by
    intro i s
    simpa only [timeReflect_eval] using (hq i s).mono hlk
  have H := reflected_dense_endpoint k a l A b hl hz M hM U F v q hk hU h0 hF hq'
  change Agree k _ (timeIntegral _) at H
  rw [timeIntegral_sum] at H
  simp only [timeIntegral_reflected_weighted,Finset.sum_add_distrib] at H
  apply H.trans
  have G := discrete_adjoint k (fun s i j=>timeEval (1-(A.mulVec 1) s) (M i j))
    (fun s t=>Polynomial.C (A s t)) (fun i=>Polynomial.C (v i))
    (fun i s=>siteLift (adjointEncode b) (timeLift primitive (F i)) s) q r
    (by intro i s; simpa [siteMix,Algebra.smul_def] using hq i s)
    (by intro i s; simpa [siteMix,Algebra.smul_def] using hr i s)
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)] at G
  have G' : Agree k (∑ i,∑ s,q i s*siteLift (adjointEncode b) (timeLift primitive (F i)) s)
      (∑ i,Polynomial.C (v i)*(∑ s,r i s)) := by
    have e : (∑ s,∑ i,Polynomial.C (v i)*r i s)=
        ∑ i,Polynomial.C (v i)*(∑ s,r i s) := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    rw [← e]
    exact G
  simpa [mul_add,Finset.sum_add_distrib] using
    (agree_refl k (∑ i,Polynomial.C (v i)*timeIntegral (F i))).add G'


end
end RKResearch.Certified.Graded.DenseLift
