module

public import ERK12WidthEighteenCyclicDormantAxisModel
public import ERK12WidthEighteenCyclicCommonCubicPorts
public import RKTwoEndpointFiveDormantGate

import Mathlib.Tactic.Ring

@[expose] public section

/-! # An original quiet living five-dormant chart cannot contain a unit dormant clock -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial
open scoped Classical Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem physical_origin_clock_zero (strict : ∀ i j,i≤j → A i j=0) :
    nodes A (0:Fin 18)=0 := by
  change (∑ k : Fin 18,A 0 k*1)=0
  exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])

/-- Once one is an actual nonorigin dormant clock, the original
origin-axis polynomial has factor \(X-1\); its reduced model has
five paid \(X(1-X)\) unit moments. Every nonzero, nonunit
dormant clock is therefore a root of the same Jacobi polynomial. -/
theorem CyclicActualHeadFrame.dormant_clock_jacobi_of_quiet_living_origin_and_unit
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    (living : b 0≠0) (quiet : firstSeed A b 0=0)
    (one : (1:K)∈originalCyclicDormantClocks A b)
    (z : K) (hz : z∈originalCyclicDormantClocks A b) (z0 : z≠0) (z1 : z≠1) :
    (twoEndpointJacobiFive K).eval z=0 := by
  have c0 := physical_origin_clock_zero strict
  obtain ⟨R,rd,read,mass⟩ :=
    M.dormant_axis_paid_model strict ho f6 nonaligned noEigen escape quiet
  have R0 : R.eval 0=1 := by rw [←c0,read 0 living quiet]; simp [coordinate]
  have rn : R≠0 := by
    intro e
    rw [e,eval_zero] at R0
    exact zero_ne_one R0
  have notOriginRead (t : K) (t0 : t≠0) (ht : t∈originalCyclicDormantClocks A b) :
      R.eval t=0 := by
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp ht
    obtain ⟨il,ig⟩ := (mem_originalCyclicDormantSites i).mp hi
    have i0 : i≠0 := by intro r; apply t0; rw [←e,r,c0]
    rw [←e,read i il ig]
    simp [coordinate,i0,Ne.symm i0]
  have unitRoot : R.IsRoot 1 := notOriginRead 1 one_ne_zero one
  obtain ⟨P,fac⟩ := dvd_iff_isRoot.mpr unitRoot
  have pn : P≠0 := by intro e; apply rn; rw [fac,e,mul_zero]
  have pd : P.natDegree≤5 := by
    rw [fac,natDegree_mul (X_sub_C_ne_zero (1:K)) pn,natDegree_X_sub_C] at rd
    omega
  have paid (k : Fin 5) : twoEndpointMoment k.val P=0 := by
    have e : X^(k.val+1)*((1-X)*P)= -(X^(k.val+1)*R) := by
      rw [fac,map_one]
      ring
    have q := mass (k.val+1) (by have := k.isLt; omega)
    rw [c0,zero_pow (by omega : k.val+1≠0),mul_zero] at q
    rw [two_endpoint_moment_apply,e,map_neg,eval_neg,q,neg_zero]
  obtain ⟨a,fit⟩ := five_two_endpoint_moments_jacobi_line pd paid
  have a0 : a≠0 := by intro e; apply pn; rw [fit,e,map_zero,zero_mul]
  have zz := notOriginRead z z0 hz
  rw [fac,eval_mul,eval_sub,eval_X,eval_C] at zz
  have pz := (mul_eq_zero.mp zz).resolve_left (sub_ne_zero.mpr z1)
  rw [fit,eval_mul,eval_C] at pz
  exact (mul_eq_zero.mp pz).resolve_left a0

variable {B : Matrix (Fin 18) (Fin 18) ℝ} {wB : Fin 18→ℝ}

/-- Under the common actual width-18 cyclic premises, exactly five
dormant clocks and a quiet living origin are impossible as soon as
any genuine dormant coordinate has clock one. It need not be the
last dormant stage, and the first marked stage may itself have
clock one. The case with no dormant unit clock remains separate. -/
theorem CyclicActualHeadFrame.real_five_dormant_living_unit_clock_false
    (strict : ∀ i j,i≤j → B i j=0) (ho : HasOrder 12 B wB)
    (f6 : WidthPureRank B 6=6) (nonaligned : firstSeed B wB≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock B) (firstSeed B wB)≠a • firstSeed B wB)
    (escape : ¬(back B wB 1).map (diag (reflectedClock B))≤back B wB 1)
    {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame B wB r U w)
    {v : Fin 18→ℝ} {P H : ℝ[X]} (T : CyclicPaidCubicProfile B wB r U w v P H)
    (five : (originalCyclicDormantClocks B wB).card=5)
    (living : wB 0≠0) (quiet : firstSeed B wB 0=0)
    (one : (1:ℝ)∈originalCyclicDormantClocks B wB) : False := by
  obtain ⟨i,ig,iv⟩ := M.pure_noncore_has_active_value strict
    (zeroSpace_mono B (by decide) T.quartic) T.outside
  have pn : P≠0 := by intro z; exact iv (by rw [T.active i ig,z,eval_zero])
  let D := originalCyclicDormantClocks B wB
  have zero : (0:ℝ)∈D := Finset.mem_image.mpr
    ⟨0,(mem_originalCyclicDormantSites 0).mpr ⟨living,quiet⟩,physical_origin_clock_zero strict⟩
  obtain ⟨x,_,_,_,xd,_,_,xc,_,fw,_⟩ :=
    M.first_last_dormant_cubic_ports strict ho f6 nonaligned noEigen escape T
  have hx : nodes B x∈D := Finset.mem_image.mpr
    ⟨x,(mem_originalCyclicDormantSites x).mpr xd,rfl⟩
  exact real_five_dormant_two_endpoint_marks_false D five zero one pn T.cubic
    (fun k=>T.dormant_hull_moments ho k.val (by rw [five]; have := k.isLt; omega))
    (M.dormant_clock_jacobi_of_quiet_living_origin_and_unit strict ho f6
      nonaligned noEigen escape living quiet one) hx xc
    (by simpa only [pow_one] using fw 1 (by decide) (by decide))
    (fw 2 (by decide) (by decide))

#print axioms CyclicActualHeadFrame.dormant_clock_jacobi_of_quiet_living_origin_and_unit
#print axioms CyclicActualHeadFrame.real_five_dormant_living_unit_clock_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
