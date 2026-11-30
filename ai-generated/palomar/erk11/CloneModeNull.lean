module

public import CloneModePool

@[expose] public section

namespace ERKPhysical.HeadBasis
open ClockMesh NativeScalar FinalQuadratic ERKEndpoint ERKEndpoint.Reviewed
open RKResearch Cards Polynomial Finset ERK11CloneLagrange NativeOrdinary
open scoped Matrix
set_option maxRecDepth 9500
set_option maxHeartbeats 800000

theorem cutoffTheta (f : Fin 17→ℝ) :
    oldNull 0 ⬝ᵥ f=
      ∑ k:Fin (nOld (0:Fin 2)),bary0 k.val*pool f k.val := by
  have h14 : (cloneIdx (0:Fin 2)).val=14 := rfl
  rw [cutDot _ _ 14 (by decide) (fun j hj=>by simp [oldNull,h14,Nat.not_lt.mpr hj])]
  have h : (∑ j∈range 14,oldNull 0 (atStage j)*f (atStage j))=
      ∑ j∈range 14,liftReal bary0 j*f (atStage j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    have h17 : j < 17 := by omega
    simp only [oldNull,h14,atStage,Nat.mod_eq_of_lt h17,ite_eq_left h,literalBarycentricTap j h]
  rw [h,show (14:Nat)=14+(0:Fin 2).val by rfl,lift_regroup]
  let F (k:Nat) := bary0 k*pool f k
  exact (Fin.sum_univ_eq_sum_range F (nOld (0:Fin 2))).symm

theorem theta_kills (t : Tree) (ht:t.order ≤ 5) :
    oldNull 0 ⬝ᵥ allProfile t=0 := by
  have old : ModeBefore (14+(0:Fin 2).val) := originalMode
  rw [cutoffTheta]
  simp_rw [pSmallForPool 0 _ t ht old]
  have a :
      (∑ k:Fin (nOld (0:Fin 2)),bary0 k.val*(site 0 k)^(t.order-1))=
        (2/iDen0 7)*∑ k:Fin (nOld (0:Fin 2)),
          (den univ (site 0) k)⁻¹*(site 0 k)^(t.order-1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [bary0,iDen0,dite_eq_left k.isLt]
    ring
  rw [a]
  have size : 1 < (univ:Finset (Fin (nOld (0:Fin 2)))).card := by decide
  have deg : ((X:ℝ[X])^(t.order-1)).degree < (((univ:Finset (Fin (nOld (0:Fin 2)))).card-1:Nat):WithBot Nat) := by
    rw [degree_X_pow]
    have e: (univ:Finset (Fin (nOld (0:Fin 2)))).card=8 := by decide
    rw [e]
    exact WithBot.coe_lt_coe.mpr (show t.order-1 < (8:Nat)-1 by omega)
  have z := ERK11CloneLagrange.barycentric_of_degree univ (site 0)
    (conjunctDistinct 0).injOn ((X:ℝ[X])^(t.order-1)) size deg
  simp only [eval_pow,eval_X] at z
  rw [z,mul_zero]

private theorem clone_profile_eval (r : Fin 2) (t : Tree) (ht:t.order ≤ 5)
    (m : ModeBefore (14+r.val)) :
    cloneOld r ⬝ᵥ allProfile t=(xFresh r)^(t.order-1) := by
  rw [nativeCompactRead]
  simp_rw [pSmallForPool r _ t ht m]
  have hD : ((X:ℝ[X])^(t.order-1)).degree < (nOld r:WithBot Nat) := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (show t.order-1 < nOld r by unfold nOld; omega)
  have h :
      ((X:ℝ[X])^(t.order-1)).degree < ((univ:Finset (Fin (nOld r))).card:WithBot Nat) := by
    rw [Finset.card_univ,Fintype.card_fin]; exact hD
  simpa only [eval_pow,eval_X] using
    ERK11CloneLagrange.reproduces univ (site r) (xFresh r)
      (conjunctDistinct r).injOn ((X:ℝ[X])^(t.order-1)) h

theorem x_null (t : Tree) (ht:t.order ≤ 5) (m : ModeBefore 15) :
    oldNull 1 ⬝ᵥ allProfile t=0 := by
  have m14 : ModeBefore (14+(0:Fin 2).val) := originalMode
  have main := clone_profile_eval 0 t ht m14
  have h14 := native_small_profiles 15 m t ht 14 (by decide) (by decide)
  rw [literalDeltaX]
  unfold dotProduct
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  unfold dotProduct at main
  rw [main]
  have a : (∑ j:Fin 17,atomX j*allProfile t j)=allProfile t 14 := by
    unfold atomX
    rw [Finset.sum_eq_single 14 (fun j _ hj=>by
      have h : j.val≠14 := fun e=>hj (Fin.ext e)
      simp [h]) (by simp)]
    simp
  rw [a,h14,show clock 14=xFresh 0 from nativeX,sub_self]

theorem cloneOwn (r : Fin 2) (t : Tree) (ht:t.order ≤ 5)
    (m:ModeBefore (14+r.val)) :
    cloneOld r ⬝ᵥ (fun i=>incoming A i (toRK t))=
      (xFresh r)^t.order+amplitude t*Gpoly.eval (xFresh r) := by
  rw [nativeCompactRead]
  simp_rw [rootedOwnPool r _ t ht m]
  let P : ℝ[X] := X^t.order+C (amplitude t)*Gpoly
  have g := Leak.degree_G
  have dg : P.natDegree ≤ 5 := by
    unfold P
    apply natDegree_add_le_of_degree_le
    · simpa [natDegree_X_pow] using ht
    · exact (natDegree_C_mul_le ..).trans g
  have hg : P.degree < ((univ:Finset (Fin (nOld r))).card:WithBot Nat) := by
    apply degree_le_natDegree.trans_lt
    rw [Finset.card_univ,Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (show P.natDegree < nOld r by unfold nOld; omega)
  have h := ERK11CloneLagrange.reproduces univ (site r) (xFresh r)
    (conjunctDistinct r).injOn P hg
  simpa [P,eval_add,eval_mul,eval_pow,eval_X,eval_C] using h


#print axioms theta_kills
#print axioms x_null
#print axioms cloneOwn
end ERKPhysical.HeadBasis
