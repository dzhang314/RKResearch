module

public import LeakBetaMoments

@[expose] public section

namespace ERKPhysical.Leak
open Cards NativeScalar FinalQuadratic Polynomial Finset
open scoped Matrix
set_option maxRecDepth 130000
set_option maxHeartbeats 0

private theorem betaSlice (P : ℝ[X]) (h:P.natDegree<6) :
    mu 10 P=mu 6 P := by
  rw [mu_apply,mu_apply]
  symm
  apply Finset.sum_subset (Finset.range_mono (by decide))
  intro j _ hj
  have hJ : 6≤j:=Nat.le_of_not_gt (by simpa [mem_range] using hj)
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le h hJ),zero_mul]

theorem pBaseMean : (∑ i:Fin 17,p i*baseH i)=v 151 := by
  have d := degree_G
  have hd : Gpoly.natDegree<(10:Nat) := by omega
  have hp : Gpoly.degree<10 := by
    refine degree_le_natDegree.trans_lt ?_
    exact WithBot.coe_lt_coe.mpr hd
  have pay := actualPolynomialShift Gpoly hp
  rw [betaSlice Gpoly (by omega),←g1_literal] at pay
  exact pay

private theorem same_away (i : Fin 17) (hu:i≠12) (hv:i≠13) (he:i≠16) :
    endH i=baseH i := by simp [endH,oldH,hu,hv,he]

private theorem pairRead (f : Fin 17→ℝ)
    (h : ∀ i:Fin 17,i≠12→i≠13→f i=0) : (∑ i:Fin 17,f i)=f 12+f 13 := by
  let s : Finset (Fin 17) := {12,13}
  have ht : ∀ i∈(univ:Finset (Fin 17)),i∉s→f i=0 := by
    intro i _ hi
    simp [s] at hi
    exact h i hi.1 hi.2
  rw [←Finset.sum_subset (Finset.subset_univ s) ht]
  exact sum_pair (by decide : (12:Fin 17)≠13)

private theorem pDiff : (∑ i:Fin 17,p i*endH i)-(∑ i:Fin 17,p i*baseH i)
    = v 6*(p 12-p 13) := by
  rw [←Finset.sum_sub_distrib]
  have h : ∀ i:Fin 17,i≠12→i≠13→p i*endH i-p i*baseH i=0 := by
    intro i hu hv
    by_cases e:i=16
    · subst i; simp [last_p_zero]
    · rw [same_away i hu hv e,sub_self]
  rw [pairRead _ h]
  have eu : endH 12=baseH 12+v 6 := by
    simp [endH,oldH,show (12:Fin 17)≠16 by decide]
  have ev : endH 13=baseH 13-v 6 := by
    simp [endH,oldH,show (13:Fin 17)≠16 by decide,
      show (13:Fin 17)≠12 by decide,sub_eq_add_neg]
  rw [eu,ev]
  ring

theorem pEndMean : (∑ i:Fin 17,p i*endH i)=0 := by
  have h := pDiff
  rw [pBaseMean,actual_p_pair] at h
  linarith only [h]

noncomputable def pPowerH (k : Nat) := ∑ i:Fin 17,p i*clock i^k*endH i
noncomputable def bPowerH (k : Nat) := ∑ i:Fin 17,b i*clock i^k*endH i

private theorem pStep (k : Nat) (hk : k<4) : pPowerH (k+1)=v 3*pPowerH k := by
  have h : pPowerH (k+1)=v 3*pPowerH k+
      ∑ i:Fin 17,p i*clock i^k*((clock i-v 3)*baseH i) := by
    rw [pPowerH,pPowerH,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    by_cases h12:i=12
    · subst i
      rw [c12]
      ring
    by_cases h13:i=13
    · subst i
      rw [c13]
      ring
    by_cases h16:i=16
    · subst i
      rw [last_p_zero]
      ring
    · rw [same_away i h12 h13 h16]
      ring
  have zero : (∑ i:Fin 17,p i*clock i^k*((clock i-v 3)*baseH i))=0 :=
    physicalLeakageMoment k hk
  rw [h,zero,add_zero]

theorem allPaidPowersH (k : Nat) (hk : k≤4) : pPowerH k=0 := by
  induction k with
  | zero => simpa [pPowerH] using pEndMean
  | succ k ih =>
    rw [pStep k (by omega),ih (by omega),mul_zero]

private theorem bStep (k : Nat) : bPowerH (k+1)=bPowerH k-pPowerH k := by
  rw [bPowerH,bPowerH,pPowerH,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ,←full_complement i]
  change b i*(clock i^k*clock i)*endH i=
    b i*clock i^k*endH i-b i*(1-clock i)*clock i^k*endH i
  ring

theorem allPaidOrdinaryPowersH (k : Nat) (hk : k≤5) : bPowerH k=0 := by
  induction k with
  | zero => simpa [bPowerH] using endH_zero_mean
  | succ k ih =>
    rw [bStep k,ih (by omega),allPaidPowersH k (by omega),sub_zero]

/-- The other genuine term in the ordinary size-eleven two-child
expansion. It follows directly from the old shifted scalar support,
the exact Jacobi divisibility, and b(1-c)=p. No rooted payout premise. -/
theorem actualEndLinearCross : ∑ i:Fin 17,b i*(clock i^5*endH i)=0 := by
  have h := allPaidOrdinaryPowersH 5 (by decide)
  simpa only [bPowerH,mul_assoc] using h

#print axioms pEndMean
#print axioms actualEndLinearCross
end ERKPhysical.Leak
