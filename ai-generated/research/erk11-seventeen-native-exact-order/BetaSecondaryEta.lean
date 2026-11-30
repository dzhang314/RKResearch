
module

public import BetaNodalMass
public import BetaPairRead
public import BetaEtaRead
public import PairMonicCleared
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset
open scoped Matrix
set_option maxRecDepth 20000
set_option maxHeartbeats 140000

def compactU : Fin (nSite (0:Fin 3)) := ⟨7,by decide⟩
noncomputable def jOld : ℝ[X] := numerβ 0 compactU
noncomputable def Kpair (m : Nat) : ℝ := betaPoly m 9 jOld
noncomputable def pairScale : ℝ := v 6*(denomβ 0 compactU)⁻¹

theorem jOldDegree : jOld.natDegree<8 := by
  change (Lagrange.nodal (univ.erase compactU) (siteβ 0)).natDegree<8
  rw [Lagrange.natDegree_nodal]
  decide

theorem jOldFactored : wholeNodalβ 0=(X-C (v 3))*jOld := by
  have he := Lagrange.nodal_eq_mul_nodal_erase (v:=siteβ (0:Fin 3)) (mem_univ compactU)
  exact he

theorem kPairComplement (m : Nat) :
    (1-v 3)*Kpair m-((m+1:Nat):ℝ)*Kpair (m+1)=leafFactorβ 0 m := by
  have h := betaComplement m 8 jOld jOldDegree
  change Kpair m-((m+1:Nat):ℝ)*Kpair (m+1)=betaPoly m 9 (X*jOld) at h
  unfold leafFactorβ
  change _=betaPoly m 9 (wholeNodalβ 0)
  rw [jOldFactored,show (X-C (v 3))*jOld=X*jOld-C (v 3)*jOld by ring,
    map_sub,←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
  change _=betaPoly m 9 (X*jOld)-v 3*Kpair m
  nlinarith only [h]

theorem literalKpair (m : Nat) (hm:1≤m) (hm3:m≤3) :
    (2*v 6)*qβ 0 m 13=pairScale*Kpair m+leakAddrβ m := by
  have h13 := qβ_coord_named 0 m hm (by change m≤5;omega) 13 (by decide)
  rw [h13]
  change (2*v 6)*((1/2)*massβ 0 m compactU+1*(leakAddrβ m/(2*v 6)))=
    (v 6*(denomβ 0 compactU)⁻¹)*betaPoly m 9 jOld+leakAddrβ m
  rw [literalMassβ 0 m hm (by change m≤5;omega) compactU,←actualBasisβ,map_smul,smul_eq_mul]
  change (2*v 6)*((1/2)*((denomβ 0 compactU)⁻¹*betaPoly m 8 jOld)+
    1*(leakAddrβ m/(2*v 6)))=(v 6*(denomβ 0 compactU)⁻¹)*betaPoly m 9 jOld+leakAddrβ m
  rw [←betaCap m 8 9 (by decide) jOld jOldDegree]
  field_simp [gap_nonzero] <;> ring

theorem pairMonicPayment (m : Nat) (hm:1≤m) (hm2:m≤2) :
    pairScale*leafFactorβ 0 m=2*v 6*qβ 0 (m+1) 13 := by
  let a := A 13 12
  let s := v 6
  let g := leakAddrβ
  let Q := fun j=>qβ 0 j 13
  have h1 : a*Q m= -(g (m+1))/s := repeatedPairAdjoint m hm (by omega)
  have h2 : a*Q (m+1)= -(g (m+2))/s := repeatedPairAdjoint (m+1) (by omega) (by omega)
  have z1 : s*(a*Q m)= -(g (m+1)) := by
    rw [h1]
    field_simp [show s≠0 from gap_nonzero]
  have z2 : s*(a*Q (m+1))= -(g (m+2)) := by
    rw [h2]
    field_simp [show s≠0 from gap_nonzero]
  have k1 : (2*s)*Q m=pairScale*Kpair m+g m := literalKpair m hm (by omega)
  have k2 : (2*s)*Q (m+1)=pairScale*Kpair (m+1)+g (m+1) :=
    literalKpair (m+1) (by omega) (by omega)
  have hG1 : (1-v 3)*g m=((m+1:Nat):ℝ)*g (m+1) := splitLeakComplement m hm (by omega)
  have hG2 : (1-v 3)*g (m+1)=((m+2:Nat):ℝ)*g (m+2) := splitLeakComplement (m+1) (by omega) (by omega)
  have he := kPairComplement m
  have nat : ((m+2:Nat):ℝ)=((m+1:Nat):ℝ)+1 := by
    rw [show m+2=m+1+1 from rfl,Nat.cast_add,Nat.cast_one]
  rw [nat] at hG2
  have E := ERK11PairMonic.monic_paid a s pairScale (1-v 3) ((m+1:Nat):ℝ)
    (leafFactorβ 0 m) (g m) (g (m+1)) (g (m+2)) (Kpair m) (Kpair (m+1)) (Q m) (Q (m+1))
    he z1 z2 k1 k2 hG1 hG2
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (show a≠0 from nonzeroPairTap))

theorem alphaPairRatio (m : Nat) (hm:1≤m) (hm2:m≤2) :
    (pairScale*nodalAtFresh 0)*alphaβ 0 m=2*v 6*qβ 0 (m+1) 13 := by
  rw [mul_assoc,alphaTimesNodal 0 m hm (by omega)]
  exact pairMonicPayment m hm hm2

theorem literalEtaX2 : etaRead 0*alphaβ 0 2=qβ 0 3 13 := by
  have r1 := alphaPairRatio 1 (by decide) (by decide)
  have r2 := alphaPairRatio 2 (by decide) (by decide)
  have g := ERK11PairMonic.multiplier_cross (pairScale*nodalAtFresh 0) (2*v 6)
    (qβ 0 2 13) (qβ 0 3 13) (alphaβ 0 1) (alphaβ 0 2) r1 r2
  have h : qβ 0 2 13*alphaβ 0 2=qβ 0 3 13*alphaβ 0 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (mul_ne_zero (by norm_num) gap_nonzero))
  apply mul_left_cancel₀ nativeAlphaX1NZ
  calc
    _=(etaRead 0*alphaβ 0 1)*alphaβ 0 2 := by ring
    _=qβ 0 2 13*alphaβ 0 2 := by rw [literalEtaX1]
    _=qβ 0 3 13*alphaβ 0 1 := h
    _=_ := mul_comm _ _

#print axioms literalEtaX2
end ERKPhysical.BetaTables

