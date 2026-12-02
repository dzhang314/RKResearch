module

public import ERK12WidthEighteenCyclicCommonCubicPorts
public import ERK12WidthEighteenCyclicDormantCubicHull
public import RKTwoEndedHankelQuadraticExit
public import RKTwoEndedHankelCubicZeroSlope

import Mathlib.Tactic.Ring

@[expose] public section

/-! # The actual five-dormant no-unit chart reaches the nonzero-slope cubic system -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem scale_paid_backward (a y : K) (P : K[X]) :
    (paidBackwardPolynomial (C a*P)).eval y=a*(paidBackwardPolynomial P).eval y := by
  simp only [paidBackwardPolynomial,formalUnitMoment,eval_sub,eval_C]
  rw [←smul_eq_C_mul,map_smul,eval_smul,eval_smul]
  simp only [smul_eq_mul]
  ring

/-- Under the actual cyclic common-frame assumptions, five distinct
dormant living clocks including the quiet living origin, with no
dormant clock one, force the measured trace into the last scalar
chart: a monic cubic with a nonzero backward parameter slope,
a true quartic root, and both exact Hankel minors. -/
theorem CyclicActualHeadFrame.five_dormant_no_unit_cubic_ingress
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→K} {P H : K[X]} (T : CyclicPaidCubicProfile A b r U w v P H)
    (five : (originalCyclicDormantClocks A b).card=5)
    (living : b 0≠0) (quiet : firstSeed A b 0=0)
    (noUnit : (1:K)∉originalCyclicDormantClocks A b) :
    ∃ x y u : K, x≠0 ∧ y≠0 ∧ x≠y ∧ y≠1 ∧
      twoEndedBackSlope x y≠0 ∧
      twoEndedBackSlope x y*u=twoEndedBackNumerator x y ∧ twoEndedBackQuartic x y=0 ∧
      twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 2=0 ∧
      twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 3=0 := by
  obtain ⟨i,ig,iv⟩ := M.pure_noncore_has_active_value strict
    (zeroSpace_mono A (by decide) T.quartic) T.outside
  have pn : P≠0 := by intro z; exact iv (by rw [T.active i ig,z,eval_zero])
  obtain ⟨a,d,a0,d0,ad,dd,chron,ac,dc,fw,bw⟩ :=
    M.first_last_dormant_cubic_ports strict ho f6 nonaligned noEigen escape T
  let D := originalCyclicDormantClocks A b
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  have origin : (0:K)∈D := Finset.mem_image.mpr
    ⟨0,(mem_originalCyclicDormantSites 0).mpr ⟨living,quiet⟩,c0⟩
  have aD : nodes A a∈D := Finset.mem_image.mpr
    ⟨a,(mem_originalCyclicDormantSites a).mpr ad,rfl⟩
  have dD : nodes A d∈D := Finset.mem_image.mpr
    ⟨d,(mem_originalCyclicDormantSites d).mpr dd,rfl⟩
  have different : a≠d := by
    intro same
    have incl : D⊆({0,nodes A a}:Finset K) := by
      intro z hz
      obtain ⟨j,js,zc⟩ := Finset.mem_image.mp hz
      obtain ⟨jb,jg⟩ := (mem_originalCyclicDormantSites j).mp js
      by_cases j0 : j=0
      · rw [←zc,j0,c0]
        exact Finset.mem_insert_self _ _
      · have both := chron j j0 jb jg
        have ja : j=a := le_antisymm (both.2.trans (ge_of_eq same)) both.1
        rw [←zc,ja]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h := Finset.card_le_card incl
    have tiny : ({0,nodes A a}:Finset K).card≤2 :=
      (Finset.card_insert_le 0 {nodes A a}).trans (by simp)
    change D.card=5 at five
    omega
  have offA : cyclicInternalNullWeights A b a≠0 :=
    fun e=>ad.1 ((cyclic_internal_null_weights_zero a).mp e).2.1
  have offD : cyclicInternalNullWeights A b d≠0 :=
    fun e=>dd.1 ((cyclic_internal_null_weights_zero d).mp e).2.1
  have clockApart : nodes A a≠nodes A d := fun e=>different
    (M.off_core_head_zero_clock_injective strict ho f6 nonaligned noEigen escape
      offA offD (M.dormant_head_zero ad.1 ad.2) (M.dormant_head_zero dd.1 dd.2) e)
  have d1 : nodes A d≠1 := fun e=>noUnit (e ▸ dD)
  let m := P.leadingCoeff⁻¹
  have mn : m≠0 := inv_ne_zero (leadingCoeff_ne_zero.mpr pn)
  let Q := C m*P
  have qm : Q.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr pn))
  have qd : Q.natDegree≤3 := (natDegree_C_mul mn).trans_le T.cubic
  have scaling (k : ℕ) : X^k*Q=C m*(X^k*P) := by dsimp only [Q]; ring
  have forward (k : Fin 2) : (primitive (X^(1+k.val)*Q)).eval (nodes A a)=0 := by
    have e := fw (1+k.val) (by omega) (by have := k.isLt; omega)
    rw [scaling,←smul_eq_C_mul,map_smul,eval_smul,e,smul_zero]
  have backward (k : ℕ) (small : k≤1) :
      (paidBackwardPolynomial (X^k*Q)).eval (nodes A d)=0 := by
    rw [scaling,scale_paid_backward,bw k small,mul_zero]
  have backward0 : (paidBackwardPolynomial Q).eval (nodes A d)=0 := by
    simpa only [pow_zero,one_mul] using backward 0 (by decide)
  have backward1 : (paidBackwardPolynomial (X*Q)).eval (nodes A d)=0 := by
    simpa only [pow_one] using backward 1 (by decide)
  have unit (k : ℕ) (small : k≤3) :
      (primitive (X^k*(Q*nodalHull D))).eval 1=0 := by
    have e : X^k*(Q*nodalHull D)=C m*(X^k*(P*nodalHull D)) := by dsimp only [Q]; ring
    rw [e,←smul_eq_C_mul,map_smul,eval_smul,T.dormant_hull_moments ho k (by rw [five]; omega),smul_zero]
  obtain ⟨h2,h3⟩ := two_ended_five_dormant_hankel_minors D five origin aD dD ac dc clockApart Q unit
  have lower := two_ended_forward_nonzero_not_linear qm.ne_zero ac forward
  rcases (show Q.natDegree=2 ∨ Q.natDegree=3 by omega) with q2|q3
  · have eq := two_ended_forward_monic_quadratic_shape qm q2 ac forward
    rw [eq] at backward0 backward1 h2
    exact (two_ended_quadratic_hankel_false d1 backward0 backward1 h2).elim
  · obtain ⟨u,eq⟩ := two_ended_forward_monic_cubic_shape qm q3 ac forward
    rw [eq] at backward0 backward1 h2 h3
    have nz : twoEndedBackSlope (nodes A a) (nodes A d)≠0 := fun e=>
      two_ended_zero_slope_hankel_false d1 backward0 backward1 e h2
    obtain ⟨clear,F,_⟩ := two_ended_cubic_backward_project d1 backward0 backward1
    exact ⟨nodes A a,nodes A d,u,ac,dc,clockApart,d1,nz,clear,F,h2,h3⟩

#print axioms CyclicActualHeadFrame.five_dormant_no_unit_cubic_ingress

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
