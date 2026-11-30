
module

public import SigmaNative

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar FinalQuadratic HeadBasis Donor Cards Polynomial Finset
open scoped Matrix
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

private theorem sigmaLate (i : Fin 17) (h : 14 ≤ i.val) : sigma i=0 := by
  simp only [sigma,oldRead,ite_eq_right (Nat.not_lt.mpr h)]

private theorem sigma_zero1 : sigma (1:Fin 17)=0 := by
  change v sigmaIds[1]! =0
  rw [sigmaRoughCode.2.2.1]
  exact zero_V
private theorem sigma_zero2 : sigma (2:Fin 17)=0 := by
  change v sigmaIds[2]! =0
  rw [sigmaRoughCode.2.2.2.1]
  exact zero_V
private theorem sigma_zero5 : sigma (5:Fin 17)=0 := by
  change v sigmaIds[5]! =0
  rw [sigmaRoughCode.2.2.2.2.1]
  exact zero_V
private theorem sigma_zero11 : sigma (11:Fin 17)=0 := by
  change v sigmaIds[11]! =0
  rw [sigmaRoughCode.2.2.2.2.2.1]
  exact zero_V
private theorem sigma_zero13 : sigma (13:Fin 17)=0 := by
  change v sigmaIds[13]! =0
  rw [sigmaRoughCode.2.2.2.2.2.2]
  exact zero_V
private theorem sigma_two : sigma (3:Fin 17)=2 := by
  change v sigmaIds[3]! =2
  rw [sigmaRoughCode.1]
  have z := (literal_rep 2 1) 13 (by decide +kernel)
  norm_num at z
  exact z
private theorem sigma_one : sigma (4:Fin 17)=1 := by
  change v sigmaIds[4]! =1
  rw [sigmaRoughCode.2.1]
  exact one_V

private theorem sum14named (f : Nat→ℝ) : (∑ i∈range 14,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13 := by
  rw [Finset.sum_range_succ f 13,Finset.sum_range_succ f 12,Finset.sum_range_succ f 11,Finset.sum_range_succ f 10,Finset.sum_range_succ f 9,Finset.sum_range_succ f 8,Finset.sum_range_succ f 7,Finset.sum_range_succ f 6,Finset.sum_range_succ f 5,Finset.sum_range_succ f 4,Finset.sum_range_succ f 3,Finset.sum_range_succ f 2,Finset.sum_range_succ f 1,Finset.sum_range_succ f 0,Finset.sum_range_zero]

private theorem sum6named (f : Nat→ℝ) : (∑ i∈range 6,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5 := by
  rw [Finset.sum_range_succ f 5,Finset.sum_range_succ f 4,Finset.sum_range_succ f 3,Finset.sum_range_succ f 2,Finset.sum_range_succ f 1,Finset.sum_range_succ f 0,Finset.sum_range_zero]


private theorem sigmaFold (f : Fin 17→ℝ) :
    sigma ⬝ᵥ f=2*f 3+f 4+
      (∑ i:Fin 6,sigma (atStage (sigmaPhy i.val))*f (atStage (sigmaPhy i.val)))+
      sigmaU*f 12 := by
  let q (i : Nat) := sigma (atStage i)*f (atStage i)
  let z (i : Nat) := sigma (atStage (sigmaPhy i))*f (atStage (sigmaPhy i))
  rw [cutDot _ _ 14 (by decide) sigmaLate]
  change (∑ j∈range 14,q j)=2*f 3+f 4+(∑ i:Fin 6,z i.val)+sigmaU*f 12
  rw [Fin.sum_univ_eq_sum_range z 6,sum14named,sum6named]
  simp only [q,z,sigmaU,sigmaPhy,Nat.reduceEqDiff,ite_true,ite_false,Nat.reduceAdd,
    show atStage 0=(0:Fin 17) by decide,
    show atStage 1=(1:Fin 17) by decide,
    show atStage 2=(2:Fin 17) by decide,
    show atStage 3=(3:Fin 17) by decide,
    show atStage 4=(4:Fin 17) by decide,
    show atStage 5=(5:Fin 17) by decide,
    show atStage 6=(6:Fin 17) by decide,
    show atStage 7=(7:Fin 17) by decide,
    show atStage 8=(8:Fin 17) by decide,
    show atStage 9=(9:Fin 17) by decide,
    show atStage 10=(10:Fin 17) by decide,
    show atStage 11=(11:Fin 17) by decide,
    show atStage 12=(12:Fin 17) by decide,
    show atStage 13=(13:Fin 17) by decide,
    sigma_zero1,sigma_zero2,sigma_zero5,sigma_zero11,sigma_zero13,sigma_two,sigma_one,zero_mul,one_mul]
  ring

private theorem sigmaActualClock (i : Fin 6) : clock (atStage (sigmaPhy i.val))=sigmaSite i := by
  fin_cases i
  · exact c0
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10

private theorem sigmaSimpleEligible :
    ∀ i:Fin 6,eligible (atStage (sigmaPhy i.val)) ∧
      (atStage (sigmaPhy i.val)).val<16 ∧ atStage (sigmaPhy i.val)≠12 ∧
      atStage (sigmaPhy i.val)≠13 := by decide +kernel

theorem sigma_rooted6 (t : ERKEndpoint.Tree) (ht:t.order≤6) :
    sigma ⬝ᵥ allProfile t=0 := by
  let e := rootedLeak t
  let k := t.order-1
  let P : ℝ[X] := X^k+C e*Gpoly
  have dp : P.natDegree≤5 := by
    unfold P
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_X_pow]
      unfold k
      omega
    · exact (natDegree_C_mul_le ..).trans Leak.degree_G
  have h6 : P.degree < 6 := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show P.natDegree < 6 by omega))
  have evalP (x : ℝ) : P.eval x=x^k+e*Gpoly.eval x := by
    simp only [P,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  have localP (i : Fin 6) :
      allProfile t (atStage (sigmaPhy i.val))=P.eval (sigmaSite i) := by
    let j := atStage (sigmaPhy i.val)
    have l := sigmaSimpleEligible i
    have b : oldH j=Gpoly.eval (clock j) := by
      have a12 : j≠12 := l.2.2.1
      have a13 : j≠13 := l.2.2.2
      simp only [oldH,baseH,clock,ite_eq_right a12,ite_eq_right a13,add_zero]
    unfold j at b
    rw [actualOldProfileMode t ht _ l.1 l.2.1,b,sigmaActualClock,evalP]
  have hC : oldH (12:Fin 17)=Gpoly.eval (v 3)+v 6 := by
    change Gpoly.eval (clock 12)+v 6=_
    rw [c12]
  have kU : allProfile t 12=(v 3)^k+e*(Gpoly.eval (v 3)+v 6) := by
    rw [actualOldProfileMode t ht _ (by decide) (by decide),c12,hC]
  rw [sigmaFold,roughBankMode t ht]
  simp_rw [localP]
  rw [sigmaPure P h6,kU,evalP,evalP,actualSigmaU]
  change 3*roughClock^k+e+(-3*(roughClock^k+e*Gpoly.eval roughClock)-
    ((3*Gpoly.eval roughClock-1)/v 6)*((v 3)^k+e*Gpoly.eval (v 3)))+
    ((3*Gpoly.eval roughClock-1)/v 6)*((v 3)^k+e*(Gpoly.eval (v 3)+v 6))=0
  field_simp [gap_nonzero] <;> ring

#print axioms sigma_rooted6
end ERKPhysical.BetaTables

