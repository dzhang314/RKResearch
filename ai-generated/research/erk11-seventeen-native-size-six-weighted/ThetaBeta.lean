
module

public import BetaPhysicalPay

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar FinalQuadratic HeadBasis Donor Cards Polynomial Finset
open ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 17000
set_option maxHeartbeats 170000

private theorem thetaAddr : ThetaIds[0]! = Donor.thetaIds := by decide +kernel

theorem theta_literal : Donor.theta=oldNull 0 := by
  funext i
  simp only [Donor.theta,Donor.oldRead,Donor.thRaw,oldNull,thetaRead,
    show (cloneIdx (0:Fin 2)).val=14 from rfl,show (0:Fin 2).val=0 from rfl,thetaAddr]

theorem theta_late (i : Fin 17) (h:14 ≤ i.val) : theta i=0 := by
  simp only [theta,oldRead,ite_eq_right (Nat.not_lt.mpr h)]

private theorem thetaRoughAddr :
    ∀ i:Fin 6,0 < i.val → thetaIds[i.val]! =zeroAddr := by decide +kernel

theorem theta_rough (i : Fin 17) (h:¬eligible i) : theta i=0 := by
  have hn : 0 < i.val ∧ i.val < 6 := by unfold eligible at h; omega
  have e := thetaRoughAddr ⟨i.val,hn.2⟩ hn.1
  unfold theta oldRead thRaw
  rw [ite_eq_left (by omega)]
  change v thetaIds[i.val]! =0
  rw [e]
  exact zero_V

theorem theta_U : theta 12=1 := by
  change v thetaIds[12]! =1
  rw [show thetaIds[12]! =oneAddr by decide]
  exact one_V
theorem theta_V : theta 13=1 := by
  change v thetaIds[13]! =1
  rw [show thetaIds[13]! =oneAddr by decide]
  exact one_V

private theorem basePoolClock (j : Fin (nOld (0:Fin 2))) (f : ℝ→ℝ) :
    pool (fun i=>f (clock i)) j.val=f (site 0 j) := by
  rw [←clone_pool_clock 0 j]
  by_cases h : j.val=7
  · rw [h,clone_pool_double,clone_pool_double,c12,c13,show (v 3+v 3)/2=v 3 by ring]
    ring
  · rw [clone_pool_regular _ _ h,clone_pool_regular _ _ h]

theorem theta_poly (P : ℝ[X]) (hP : P.degree < 7) :
    theta ⬝ᵥ (fun i=>P.eval (clock i))=0 := by
  rw [theta_literal,cutoffTheta]
  have ev :
      (∑ j:Fin (nOld (0:Fin 2)),bary0 j.val*pool (fun i=>P.eval (clock i)) j.val)=
        ∑ j:Fin (nOld (0:Fin 2)),bary0 j.val*P.eval (site 0 j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [basePoolClock j (fun x=>P.eval x)]
  rw [ev]
  have a :
      (∑ j:Fin (nOld (0:Fin 2)),bary0 j.val*P.eval (site 0 j))=
        (2/iDen0 7)*∑ j:Fin (nOld (0:Fin 2)),
          (den univ (site 0) j)⁻¹*P.eval (site 0 j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [bary0,iDen0,dite_eq_left j.isLt]
    ring
  rw [a]
  have n : (univ:Finset (Fin (nOld (0:Fin 2)))).card=8 := by decide
  have hn : 1 < (univ:Finset (Fin (nOld (0:Fin 2)))).card := by omega
  have d : P.degree < (((univ:Finset (Fin (nOld (0:Fin 2)))).card-1:Nat):WithBot Nat) := by
    rw [n]
    exact hP
  rw [ERK11CloneLagrange.barycentric_of_degree univ (site 0) (conjunctDistinct 0).injOn P hn d,mul_zero]

private theorem dotOldH (w : Fin 17→ℝ) :
    w ⬝ᵥ oldH=(w ⬝ᵥ (fun i=>Gpoly.eval (clock i)))+v 6*(w 12-w 13) := by
  let signed (i : Fin 17) : ℝ := if i=12 then v 6 else if i=13 then -v 6 else 0
  have a : oldH=(fun i=>Gpoly.eval (clock i))+signed := rfl
  rw [a]
  simp only [dotProduct,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  congr 1
  have e (i : Fin 17) :
      w i*signed i=(if i=12 then w i*v 6 else 0)-(if i=13 then w i*v 6 else 0) := by
    by_cases h:i=12
    · simp [signed,h]
    · by_cases h2:i=13 <;> simp [signed,h,h2]
  simp_rw [e,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem theta_H : theta ⬝ᵥ oldH=0 := by
  have hG : Gpoly.degree < 7 := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show Gpoly.natDegree < 7 by have := Leak.degree_G; omega))
  rw [dotOldH,theta_poly Gpoly hG,theta_U,theta_V,sub_self,mul_zero,add_zero]

theorem lambda_bottom (i : Fin 17) (h:i.val≥14∨¬eligible i) : lambda i=0 := by
  unfold lambda
  rcases h with a|a
  · rw [theta_late i a,zero_mul]
  · rw [theta_rough i a,zero_mul]

theorem lambda_poly (P : ℝ[X]) (hP : ((X-C (v 3))*P).degree < 7) :
    lambda ⬝ᵥ (fun i=>P.eval (clock i))=0 := by
  have h : lambda ⬝ᵥ (fun i=>P.eval (clock i))=
      theta ⬝ᵥ (fun i=>((X-C (v 3))*P).eval (clock i)) := by
    simp only [dotProduct,lambda,eval_mul,eval_sub,eval_X,eval_C]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h,theta_poly _ hP]

theorem lambda_H : lambda ⬝ᵥ oldH=0 := by
  have hG : ((X-C (v 3))*Gpoly).degree < 7 := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show ((X-C (v 3))*Gpoly).natDegree < 7 by
      have h := Leak.degree_Beta_le 0
      simpa only [pow_zero,one_mul,zero_add] using Nat.lt_succ_of_le h))
  have h12 : lambda 12=0 := by rw [lambda,c12,sub_self,mul_zero]
  have h13 : lambda 13=0 := by rw [lambda,c13,sub_self,mul_zero]
  rw [dotOldH,lambda_poly Gpoly hG,h12,h13,sub_self,mul_zero,add_zero]

private theorem supported_mode (w:Fin 17→ℝ) (support:∀ i:Fin 17,i.val≥16∨¬eligible i→w i=0)
    (t:ERKEndpoint.Tree) (ht:t.order≤6) :
    w ⬝ᵥ allProfile t=
      (w ⬝ᵥ (fun i=>clock i^(t.order-1)))+rootedLeak t*(w ⬝ᵥ oldH) := by
  simp only [dotProduct,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hu : i.val<16
  · by_cases h : eligible i
    · rw [actualOldProfileMode t ht i h hu]
      ring
    · simp only [support i (Or.inr h),zero_mul,mul_zero,add_zero]
  · simp only [support i (Or.inl (by omega)),zero_mul,mul_zero,add_zero]

theorem theta_rooted6 (t : ERKEndpoint.Tree) (ht:t.order≤6) :
    theta ⬝ᵥ allProfile t=0 := by
  rw [supported_mode theta (fun i h=>by
    rcases h with e|e
    · exact theta_late i (by omega)
    · exact theta_rough i e) t ht,theta_H,mul_zero,add_zero]
  have d : ((X:ℝ[X])^(t.order-1)).degree < 7 := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (show t.order-1<7 by omega)
  simpa only [eval_pow,eval_X] using theta_poly _ d

theorem lambda_rooted6 (t : ERKEndpoint.Tree) (ht:t.order≤6) :
    lambda ⬝ᵥ allProfile t=0 := by
  rw [supported_mode lambda (fun i h=>by
    rcases h with e|e
    · exact lambda_bottom i (Or.inl (by omega))
    · exact lambda_bottom i (Or.inr e)) t ht,lambda_H,mul_zero,add_zero]
  have d : ((X-C (v 3))*(X:ℝ[X])^(t.order-1)).degree < 7 := by
    apply degree_le_natDegree.trans_lt
    have h := natDegree_mul_le (p:=(X-C (v 3):ℝ[X])) (q:=(X:ℝ[X])^(t.order-1))
    rw [natDegree_X_sub_C,natDegree_X_pow] at h
    exact WithBot.coe_lt_coe.mpr (show ((X-C (v 3))*(X:ℝ[X])^(t.order-1)).natDegree<7 by omega)
  simpa only [eval_pow,eval_X] using lambda_poly _ d

#print axioms theta_rooted6
#print axioms lambda_rooted6
end ERKPhysical.BetaTables

