module

public import BetaBaryCore
public import ThetaBeta
public import DonorFront
public import BetaCloneFrame
public import Mathlib.Tactic.LinearCombination
public import ActiveWeighted
public import Staircase
public import BaseWindow14

@[expose] public section

set_option Elab.async false

-- BetaThetaFactor


namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset Donor ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 230000

theorem literalThetaBarycentric (f : Fin 17→ℝ) :
    theta ⬝ᵥ f=(2/iDen0 7)*compactBaryβ 0 f := by
  rw [theta_literal,cutoffTheta,compactBaryβ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [bary0,iDen0,dite_eq_left i.isLt]
  have s : siteβ (0:Fin 3)=site (0:Fin 2) := funext (beforeSites 0)
  change (2*(den univ (site 0) i)⁻¹ / iDen0 7)*pool f i.val =
    2/iDen0 7*((denomβ 0 i)⁻¹*pool f i.val)
  have hd : denomβ 0 i=den univ (site 0) i := by
    unfold denomβ den
    rw [s]
    rfl
  rw [hd]
  ring

theorem thetaDenomNonzero : iDen0 7≠0 := by
  rw [iDen0,dite_eq_left (by decide : 7<nOld (0:Fin 2))]
  exact inv_ne_zero (trueDenNonzero 0 ⟨7,by decide⟩)

#print axioms literalThetaBarycentric
end ERKPhysical.BetaTables

-- BetaBaseAdjoint

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Donor Finset ERKEndpoint
open scoped Matrix
set_option maxRecDepth 19000
set_option maxHeartbeats 160000

theorem baseFirstThreeVector (m : Nat) (hm:1≤m) (h3:m≤3) :
    qβ 0 m ᵥ* A=qβ 0 (m+1)-(qβ 0 (m+1) 13) • theta := by
  let k := m-1
  have hk : k<3 := by unfold k;omega
  have e := literalAllAdjoints k (by omega)
  rw [leftStrictRows k hk,rightStrictRows k hk] at e
  have q0 : qβ 0 m=q k := qβ_old m
  have q1 : qβ 0 (m+1)=q (k+1) := by
    rw [qβ_old,show m+1-1=k+1 by unfold k; omega]
  rw [←q0,←q1] at e
  exact e

theorem baseFirstThreeAdvance (m : Nat) (hm:1≤m) (h3:m≤3) (t : Tree) :
    qβ 0 m ⬝ᵥ allProfile (.graft .leaf t)=
      (t.order:ℝ)*((qβ 0 (m+1) ⬝ᵥ allProfile t)-qβ 0 (m+1) 13*(theta ⬝ᵥ allProfile t)) := by
  rw [weightedTreeAdvance,baseFirstThreeVector m hm h3,adjoint_dot_sub,adjoint_dot_scale]

theorem baseFourthAdvance (t : Tree) (ht:t.order≤6) :
    qβ 0 4 ⬝ᵥ allProfile (.graft .leaf t)=
      (t.order:ℝ)*((qβ 0 5 ⬝ᵥ allProfile t)-qβ 0 5 13*(theta ⬝ᵥ allProfile t)) := by
  have e := literalAllAdjoints 4 (by decide)
  rw [leftQFourth,rightQFourth] at e
  have h4 : qβ 0 4=q 3 := qβ_old 4
  have h5 : qβ 0 5=q 4 := qβ_old 5
  rw [weightedTreeAdvance,h4,e,adjoint_dot_add,adjoint_dot_add,adjoint_dot_scale,
    adjoint_dot_scale,lambda_rooted6 t ht,sigma_rooted6 t ht,mul_zero,mul_zero,add_zero,add_zero,
    adjoint_dot_sub,adjoint_dot_scale,h5]

theorem thetaAdvanceNull (t : Tree) (ht:t.order≤6) :
    theta ⬝ᵥ allProfile (.graft .leaf t)=0 := by
  have h := literalAllAdjoints 3 (by decide)
  rw [leftThetaRow,rightThetaRow] at h
  rw [weightedTreeAdvance,h,adjoint_dot_add,adjoint_dot_scale,adjoint_dot_scale,
    lambda_rooted6 t ht,sigma_rooted6 t ht,mul_zero,mul_zero,add_zero,mul_zero]

theorem deltaAdvancePhysical (r : Fin 2) (t : Tree) :
    deltaβ r ⬝ᵥ allProfile (.graft .leaf t)=
      (t.order:ℝ)*etaRead r*(oldNull r ⬝ᵥ allProfile t) := by
  rw [weightedTreeAdvance,←Matrix.dotProduct_mulVec,delta_read_advance,mul_assoc]


#print axioms baseFirstThreeAdvance
#print axioms thetaAdvanceNull
end ERKPhysical.BetaTables

-- BetaBaseLeaf

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset Donor
open scoped Matrix

noncomputable def thetaScale : ℝ := 2/iDen0 7
noncomputable def gammaBaseβ (m : Nat) : ℝ := leafFactorβ 0 m/thetaScale

theorem thetaScaleNZ : thetaScale≠0 :=
  div_ne_zero (by norm_num) thetaDenomNonzero

theorem thetaClock (f : Fin 17→ℝ) :
    theta ⬝ᵥ (fun i=>clock i*f i)=v 3*(theta ⬝ᵥ f)+(lambda ⬝ᵥ f) := by
  simp only [dotProduct,lambda,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


theorem weightedLeafScaled (r : Fin 3) (m : Nat) (hm:1≤m) (paid:m≤4)
    (hm':m+1≤(if r.val=0 then 5 else 3)) (f w : Fin 17→ℝ)
    (c : ℝ) (hc:c≠0) (h : w ⬝ᵥ f=c*compactBaryβ r f) :
    qβ r m ⬝ᵥ (fun j=>clock j*f j) =
      (qβ r m ⬝ᵥ f)-((m+1:Nat):ℝ)*(qβ r (m+1) ⬝ᵥ f)-
        (leafFactorβ r m/c)*(w ⬝ᵥ f) := by
  rw [h]
  have e : (leafFactorβ r m/c)*(c*compactBaryβ r f)=leafFactorβ r m*compactBaryβ r f := by
    field_simp [hc]
  rw [e]
  linear_combination -(nativeLeafUnscaled r m hm paid hm' f)

theorem baseQLeaf (m : Nat) (hm:1≤m) (h4:m≤4) (f : Fin 17→ℝ) :
    qβ 0 m ⬝ᵥ (fun j=>clock j*f j) =
      (qβ 0 m ⬝ᵥ f)-((m+1:Nat):ℝ)*(qβ 0 (m+1) ⬝ᵥ f)-gammaBaseβ m*(theta ⬝ᵥ f) :=
  weightedLeafScaled 0 m hm h4 (by change m+1≤5;omega) f theta thetaScale
    thetaScaleNZ (literalThetaBarycentric f)


#print axioms baseQLeaf
end ERKPhysical.BetaTables

-- ActiveBaseInterface

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Donor ERKEndpoint ERKEndpoint.Reviewed
open RKResearch Polynomial
open scoped Matrix
set_option maxRecDepth 25000
set_option maxHeartbeats 230000

noncomputable def baseOn (m : Nat) : StageRead ActiveStage ℝ := readActive (qβ 0 m)
noncomputable def TOn : StageRead ActiveStage ℝ := readActive theta
noncomputable def LOn : StageRead ActiveStage ℝ := readActive lambda
theorem q0Supported (m : Nat) (hm:1≤m) (h5:m≤5) : supportedActive (qβ 0 m) :=
  qSupported 0 m hm (by exact h5)
theorem stageBase6 (m : Nat) (hm:1≤m) (h5:m≤5) :
    Pays PActive (baseOn m) (scalarModel m) 6 := by
  intro t ht
  rw [baseOn,profileReadActive _ (q0Supported m hm h5)]
  exact qβ_rooted6 0 m hm (by exact h5) t ht

theorem stageThetaBase : TOn (fun _=>1)=0 := by
  have d : (1:ℝ[X]).degree < 7 := by
    rw [Polynomial.degree_one]
    exact WithBot.coe_lt_coe.mpr (by decide : (0:Nat)<7)
  have e : (theta ⬝ᵥ (fun _:Fin 17=>(1:ℝ)))=0 := by
    simpa only [Polynomial.eval_one] using theta_poly (1:ℝ[X]) d
  exact (readActive_restriction theta thetaSupported (fun _:Fin 17=>(1:ℝ))).trans e

theorem stageThetaAdj (t : Tree) (ht:t.order≤6) :
    TOn (fun i=>PActive i t)=0 := by
  rw [TOn,primitiveReadActive theta thetaSupported]
  exact thetaAdvanceNull t ht

theorem stageLamNull : Pays PActive LOn (fun _=>0) 6 := by
  intro t ht
  rw [LOn,profileReadActive lambda lambdaSupported]
  exact lambda_rooted6 t ht

theorem stageThetaLeaf (f : ActiveStage→ℝ) :
    TOn (fun i=>cActive i*f i)=v 3*TOn f+1*LOn f := by
  unfold TOn LOn readActive
  rw [cActive_extended,thetaClock,one_mul]

theorem stageBaseAdj (m : Nat) (hm:1≤m) (h4:m≤4) (t : Tree)
    (_:t.order≤7) (hmt:t.order+m≤10) :
    baseOn m (fun i=>PActive i t)=
      (t.order:ℝ)*(baseOn (m+1) (fun i=>Tree.profile (PActive i) t)-
        qβ 0 (m+1) 13*TOn (fun i=>Tree.profile (PActive i) t)) := by
  unfold baseOn TOn
  rw [primitiveReadActive _ (q0Supported m hm (by omega)),
    profileReadActive _ (q0Supported (m+1) (by omega) (by omega)),
    profileReadActive _ thetaSupported]
  by_cases h3 : m≤3
  · exact baseFirstThreeAdvance m hm h3 t
  · have e : m=4 := by omega
    subst m
    exact baseFourthAdvance t (by omega)

theorem stageBaseLeaf (m : Nat) (hm:1≤m) (h4:m≤4) (f : ActiveStage→ℝ) :
    baseOn m (fun i=>cActive i*f i)=
      baseOn m f-((m+1:Nat):ℝ)*baseOn (m+1) f-gammaBaseβ m*TOn f := by
  unfold baseOn TOn readActive
  rw [cActive_extended]
  exact baseQLeaf m hm h4 (extendActive f)


end ERKPhysical.BetaTables

-- BaseExactEight


namespace ERKPhysical.BetaTables
open ERKEndpoint ClockMesh Cards

theorem actualOriginalWindow :
    (∀ m,1≤m→m≤3→Pays PActive (baseOn m) (scalarModel m) 8) ∧
      Pays PActive TOn (fun _=>0) 7 :=
  paid_base_14 PActive cActive primitiveSmallActive baseOn TOn LOn (fun n:Nat=>(n:ℝ))
    scalarModel (fun m=>qβ 0 (m+1) 13) gammaBaseβ (v 3) 1 modelUnary modelComplement
    stageBase6 stageThetaBase stageThetaAdj stageThetaLeaf stageLamNull stageBaseAdj stageBaseLeaf

#print axioms actualOriginalWindow
end ERKPhysical.BetaTables

