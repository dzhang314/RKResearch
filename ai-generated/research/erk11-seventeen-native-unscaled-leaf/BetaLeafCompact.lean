
module

public import BetaPhysicalPay
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar FinalQuadratic HeadBasis Cards Polynomial Finset
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 190000

noncomputable def wholeNodalβ (r : Fin 3) : ℝ[X] :=
  Lagrange.nodal univ (siteβ r)
noncomputable def compactBaryβ (r : Fin 3) (f : Fin 17→ℝ) : ℝ :=
  ∑ i:Fin (nSite r),(denomβ r i)⁻¹*pool f i.val
noncomputable def leafFactorβ (r : Fin 3) (m : Nat) : ℝ :=
  betaPoly m (nSite r+1) (wholeNodalβ r)

theorem nodal_mul_basisβ (r : Fin 3) (i : Fin (nSite r)) :
    (X-C (siteβ r i))*Lagrange.basis univ (siteβ r) i=
      (denomβ r i)⁻¹ • wholeNodalβ r := by
  rw [←actualBasisβ,Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul]
  unfold wholeNodalβ numerβ
  rw [Lagrange.nodal_eq_mul_nodal_erase (mem_univ i)]
  change (X-C (siteβ r i))* (C ((denomβ r i)⁻¹) *
    ∏ j∈univ.erase i,(X-C (siteβ r j))) =
    C ((denomβ r i)⁻¹)*((X-C (siteβ r i))*
      ∏ j∈univ.erase i,(X-C (siteβ r j)))
  ring

theorem compactComplementCoord (r : Fin 3) (m : Nat) (hm:1≤m)
    (hm':m+1≤(if r.val=0 then 5 else 3)) (i : Fin (nSite r)) :
    (1-siteβ r i)*massβ r m i-((m+1:Nat):ℝ)*massβ r (m+1) i=
      leafFactorβ r m*(denomβ r i)⁻¹ := by
  let P := Lagrange.basis univ (siteβ r) i
  have degP : P.natDegree < nSite r := by
    have q := Lagrange.natDegree_basis (siteDistinct r).injOn (mem_univ i)
    change P.natDegree=(univ:Finset (Fin (nSite r))).card-1 at q
    rw [Finset.card_univ,Fintype.card_fin] at q
    rw [q]
    unfold nSite
    omega
  have hRec := betaComplement m (nSite r) P degP
  have h :
      betaPoly m (nSite r+1) ((X-C (siteβ r i))*P)=
        betaPoly m (nSite r+1) (X*P)-siteβ r i*betaPoly m (nSite r+1) P := by
    rw [sub_mul,map_sub,←Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
  have hN := nodal_mul_basisβ r i
  rw [hN,map_smul,smul_eq_mul] at h
  rw [literalMassβ r m hm (by omega) i,literalMassβ r (m+1) (by omega) hm' i]
  change (1-siteβ r i)*betaPoly m (nSite r) P-
    ((m+1:Nat):ℝ)*betaPoly (m+1) (nSite r) P=leafFactorβ r m*(denomβ r i)⁻¹
  rw [←betaCap m (nSite r) (nSite r+1) (by omega) P degP,
    ←betaCap (m+1) (nSite r) (nSite r+1) (by omega) P degP]
  unfold leafFactorβ
  nlinarith only [hRec,h]

theorem pool_times_clockβ (r : Fin 3) (i : Fin (nSite r)) (f : Fin 17→ℝ) :
    pool (fun j=>clock j*f j) i.val=siteβ r i*pool f i.val := by
  rw [←clock_poolβ r i]
  by_cases h : i.val=7
  · rw [h,clone_pool_double,clone_pool_double,clone_pool_double,c12,c13]
    ring
  · rw [clone_pool_regular _ _ h,clone_pool_regular _ _ h,clone_pool_regular _ _ h]

theorem nativeLeafUnscaled (r : Fin 3) (m : Nat) (hm:1≤m) (paid:m≤4)
    (hm':m+1≤(if r.val=0 then 5 else 3)) (f : Fin 17→ℝ) :
    (qβ r m ⬝ᵥ f)-((m+1:Nat):ℝ)*(qβ r (m+1) ⬝ᵥ f)-
      (qβ r m ⬝ᵥ (fun j=>clock j*f j))=
      leafFactorβ r m*compactBaryβ r f := by
  have H (i : Fin (nSite r)) :
      massβ r m i*pool (fun j=>clock j*f j) i.val=
        (massβ r m i*siteβ r i)*pool f i.val := by
    rw [pool_times_clockβ r i f]
    ring
  have sumC :
      (∑ i:Fin (nSite r),massβ r m i*pool (fun j=>clock j*f j) i.val)=
        ∑ i:Fin (nSite r),(massβ r m i*siteβ r i)*pool f i.val :=
    Finset.sum_congr rfl (fun i _=>H i)
  let B (j : Nat) := leakAddrβ j/(2*v 6)
  have hs : (1-v 3)*B m=((m+1:Nat):ℝ)*B (m+1) := by
    have e := splitLeakComplement m hm paid
    unfold B leakAddrβ
    linear_combination ((2*v 6)⁻¹)*e
  rw [qβ_dot r m hm (by omega) f,qβ_dot r (m+1) (by omega) hm' f,
    qβ_dot r m hm (by omega) (fun j=>clock j*f j),sumC,c12,c13]
  change ((∑ i:Fin (nSite r),massβ r m i*pool f i.val)+B m*(f 13-f 12))-
    ((m+1:Nat):ℝ)*((∑ i:Fin (nSite r),massβ r (m+1) i*pool f i.val)+B (m+1)*(f 13-f 12))-
    ((∑ i:Fin (nSite r),(massβ r m i*siteβ r i)*pool f i.val)+B m*(v 3*f 13-v 3*f 12))=_
  have sel : B m*(f 13-f 12)-((m+1:Nat):ℝ)*(B (m+1)*(f 13-f 12))-
      B m*(v 3*f 13-v 3*f 12)=0 := by
    linear_combination (f 13-f 12)*hs
  have red :
      ((∑ i:Fin (nSite r),massβ r m i*pool f i.val)+B m*(f 13-f 12))-
      ((m+1:Nat):ℝ)*((∑ i:Fin (nSite r),massβ r (m+1) i*pool f i.val)+B (m+1)*(f 13-f 12))-
      ((∑ i:Fin (nSite r),(massβ r m i*siteβ r i)*pool f i.val)+B m*(v 3*f 13-v 3*f 12)) =
       (∑ i:Fin (nSite r),massβ r m i*pool f i.val)-
       ((m+1:Nat):ℝ)*(∑ i:Fin (nSite r),massβ r (m+1) i*pool f i.val)-
       (∑ i:Fin (nSite r),(massβ r m i*siteβ r i)*pool f i.val) := by
    linear_combination sel
  rw [red,compactBaryβ,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e := compactComplementCoord r m hm hm' i
  linear_combination (pool f i.val)*e

#print axioms compactComplementCoord
#print axioms nativeLeafUnscaled
end ERKPhysical.BetaTables

