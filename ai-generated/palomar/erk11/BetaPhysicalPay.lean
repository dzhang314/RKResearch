
module

public import BetaPhysicalSum
public import BetaJacobiPay

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh NativeScalar FinalQuadratic HeadBasis Polynomial Finset
open ERKEndpoint ERKEndpoint.Reviewed ERKShort
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 180000

theorem clock_poolβ (r : Fin 3) (k : Fin (nSite r)) :
    pool clock k.val=siteβ r k := by
  have hk := k.isLt
  unfold nSite at hk
  have every : k.val=0∨k.val=1∨k.val=2∨k.val=3∨k.val=4∨k.val=5∨k.val=6∨
      k.val=7∨k.val=8∨k.val=9 := by omega
  change pool clock k.val=v nodeIds[k.val]!
  rcases every with j|j|j|j|j|j|j|j|j|j
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 0)=(0:Fin 17) by decide,c0]
    rfl
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 1)=(6:Fin 17) by decide,c6]
    rfl
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 2)=(7:Fin 17) by decide,c7]
    rfl
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 3)=(8:Fin 17) by decide,c8]
    rfl
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 4)=(9:Fin 17) by decide,c9]
    rfl
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 5)=(10:Fin 17) by decide,c10]
    rfl
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 6)=(11:Fin 17) by decide,c11]
    rfl
  · rw [j,clone_pool_double,c12,c13,show nodeIds[7]! =3 by decide]
    ring
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 8)=(14:Fin 17) by decide,c14]
    rfl
  · rw [j,clone_pool_regular _ _ (by decide),show atStage (activeAt 9)=(15:Fin 17) by decide,c15]
    rfl

theorem clock_map_poolβ (r : Fin 3) (j : Fin (nSite r)) (f : ℝ→ℝ) :
    pool (fun i=>f (clock i)) j.val=f (siteβ r j) := by
  rw [←clock_poolβ r j]
  by_cases h : j.val=7
  · rw [h,clone_pool_double,clone_pool_double,c12,c13,show (v 3+v 3)/2=v 3 by ring]
    ring
  · rw [clone_pool_regular _ _ h,clone_pool_regular _ _ h]

theorem qβ_polynomial (r : Fin 3) (m : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) (P : ℝ[X])
    (hP:P.degree < (nSite r:WithBot Nat)) :
    qβ r m ⬝ᵥ (fun i=>P.eval (clock i))=betaPoly m (nSite r) P := by
  rw [qβ_dot r m hm hm']
  have hC :
      (∑ i:Fin (nSite r),massβ r m i*pool (fun j=>P.eval (clock j)) i.val)=
        ∑ i:Fin (nSite r),massβ r m i*P.eval (siteβ r i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [clock_map_poolβ r i (fun x=>P.eval x)]
  rw [hC]
  have z : P.eval (clock 13)-P.eval (clock 12)=0 := by rw [c12,c13,sub_self]
  rw [z,mul_zero,add_zero]
  exact polynomialβ r m hm hm' P hP

theorem qβ_monomial (r : Fin 3) (m k : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) (hk:k<nSite r) :
    qβ r m ⬝ᵥ (fun i=>clock i^k)=Mpow m k := by
  have hP : ((X:ℝ[X])^k).degree < (nSite r:WithBot Nat) := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hk
  have h := qβ_polynomial r m hm hm' ((X:ℝ[X])^k) hP
  simpa only [eval_pow,eval_X,monomialBeta m k (nSite r) hk] using h

theorem gap_nonzero : v 6≠0 := nz_sound (by decide +kernel)

theorem qβ_leakage (r : Fin 3) (m : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) :
    qβ r m ⬝ᵥ oldH=0 := by
  have H : oldH=(fun i=>Gpoly.eval (clock i))+
      (v 6) • (fun i:Fin 17=>if i=12 then (1:ℝ) else if i=13 then -1 else 0) := by
    funext j
    change oldH j=Gpoly.eval (clock j)+v 6*(if j=12 then 1 else if j=13 then -1 else 0)
    by_cases a : j=12
    · simp only [oldH,baseH,clock,ite_eq_left a,mul_one]
    · by_cases b : j=13 <;> simp [oldH,baseH,clock,a,b]
  have dotAdd (a f g : Fin 17→ℝ) : a ⬝ᵥ (f+g)=a⬝ᵥf+a⬝ᵥg := by
    simp only [dotProduct,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have dotScale (a f : Fin 17→ℝ) (d : ℝ) : a ⬝ᵥ (d • f)=d*(a⬝ᵥf) := by
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have dG : Gpoly.natDegree<nSite r := by have := Leak.degree_G;unfold nSite;omega
  have deg : Gpoly.degree < (nSite r:WithBot Nat) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr dG)
  rw [H,dotAdd,dotScale,qβ_polynomial r m hm hm' Gpoly deg]
  have dg : betaPoly m (nSite r) Gpoly=leakAddrβ m := by
    have a : (6:Nat)≤nSite r := by unfold nSite; omega
    have d : Gpoly.natDegree<6 := by have := Leak.degree_G; omega
    rw [betaCap _ 6 (nSite r) a Gpoly d,leakAddrβ,leakageMass6]
    have hh : m≤5 := by split at hm' <;> omega
    omega
  rw [dg]
  have J : (fun i:Fin 17=>if i=12 then (1:ℝ) else if i=13 then -1 else 0)=
      (fun i:Fin 17=>if i=12 then (1:ℝ) else 0)-
      (fun i:Fin 17=>if i=13 then (1:ℝ) else 0) := by
    funext i
    by_cases a:i=12
    · have b:i≠13 := by intro b; subst i; contradiction
      simp [a]
    · by_cases b:i=13 <;> simp [a,b]
  have WW :
      qβ r m ⬝ᵥ (fun i:Fin 17=>if i=12 then (1:ℝ) else if i=13 then -1 else 0) =
        qβ r m 12-qβ r m 13 := by
    rw [J]
    simp only [dotProduct,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [WW,qβ_coord_named r m hm hm' 12 (by omega),qβ_coord_named r m hm hm' 13 (by omega)]
  change leakAddrβ m+v 6*((1/2)*poolAddrβ r m 7+(-1)*(leakAddrβ m/(2*v 6))-
    ((1/2)*poolAddrβ r m 7+1*(leakAddrβ m/(2*v 6))))=0
  field_simp [gap_nonzero]; ring

noncomputable def rootedLeak (t : Tree) : ℝ := ERK11HighInduction.profileAmplitude amplitude t

theorem actualOldProfileMode (t : Tree) (ht:t.order≤6) (i : Fin 17)
    (hi:eligible i) (old:i.val<16) :
    allProfile t i=clock i^(t.order-1)+rootedLeak t*oldH i := by
  rw [allProfile,←profile_eq]
  exact ERK11HighInduction.profile_small_mode (fun s=>incoming A i (toRK s))
    (clock i) (oldH i) amplitude (fun s hs=>by rw [amplitude,lowAmplitude_small s hs,mul_zero])
    (fun s hs=>throughY s hs i hi old) t ht

theorem qβ_rooted6 (r : Fin 3) (m : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) (t : Tree) (ht:t.order≤6) :
    qβ r m ⬝ᵥ allProfile t=scalarModel m t.order := by
  have h :
      qβ r m ⬝ᵥ allProfile t=
        qβ r m ⬝ᵥ (fun i=>clock i^(t.order-1))+
          rootedLeak t*(qβ r m ⬝ᵥ oldH) := by
    simp only [dotProduct,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hR := r.isLt
    by_cases late : 14+r.val ≤ i.val
    · simp [qβ_late r m i late]
    by_cases ok : eligible i
    · rw [actualOldProfileMode t ht i ok (by omega)]
      ring
    · have e : 0 < i.val ∧ i.val < 6 := by unfold eligible at ok; omega
      simp [qβ_rough r m hm hm' i e.1 e.2]
  rw [h,qβ_leakage r m hm hm',mul_zero,add_zero]
  exact qβ_monomial r m (t.order-1) hm hm' (by unfold nSite; omega)

#print axioms qβ_polynomial
#print axioms qβ_leakage
#print axioms qβ_rooted6
end ERKPhysical.BetaTables

