module

public import ERK12WidthEighteenCyclicRankTwoDormantPorts
public import ERK12WidthEighteenCyclicRankTwoActivePorts
public import RKWeightXJacobiSmallFactorContact

import Mathlib.Tactic.Ring

@[expose] public section

/-! # The actual real exits supplied by the weight-X Jacobi quintic -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

private theorem small_factor_paid_moments_false {n : ℕ} (shape : n=2 ∨ n=3)
    {P Q : ℝ[X]} (pd : P.natDegree≤n) (qd : Q.natDegree≤5-n) (pn : P≠0) (qn : Q≠0)
    {x : ℝ} (root : (P*Q).eval x=0)
    (moments : ∀ k : Fin 5,(primitive (X^(1+k.val)*(P*Q))).eval 1=0)
    (forward : (primitive (X*P)).eval x=0) : False := by
  have le : n≤5 := by rcases shape with e|e <;> omega
  have deg : (P*Q).natDegree≤5 := (natDegree_mul_le_of_le pd qd).trans (by omega)
  obtain ⟨a,fit⟩ := degree_five_weight_x_unit_moments_jacobi_line deg moments
  have an : a≠0 := by
    intro e
    exact mul_ne_zero pn qn (by rw [fit,e,map_zero,zero_mul])
  have rx : (weightXJacobiFive ℝ).eval x=0 := by
    rw [fit,eval_mul,eval_C] at root
    exact (mul_eq_zero.mp root).resolve_left an
  exact real_weight_x_jacobi_small_factor_contact shape pd qd an fit rx forward

/-- In the original quiet-living chart, a cubic trace is impossible
by the first dormant forward primitive alone. This does not use
the separate last dormant backward primitive. -/
theorem CyclicActualHeadFrame.real_rank_two_quiet_living_cubic_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : ℝ,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (M : CyclicActualHeadFrame A b 2 U w) (living : b 0≠0) (quiet : firstSeed A b 0=0)
    {R H : ℝ[X]} (T : CyclicPaidQuarticHead A b w R H) (cubic : R.natDegree=3) : False := by
  obtain ⟨i,j,_,_,_,nx,ny,ne,clock,forward,_⟩ :=
    M.rank_two_quiet_living_dormant_ports strict ho f6 nonaligned noEigen escape living quiet T
  let x := nodes A i
  let y := nodes A j
  let D := originalCyclicDormantClocks A b
  let Q := (X-C x)*(X-C y)
  have xNot : x∉({y}:Finset ℝ) := by simpa only [Finset.mem_singleton] using ne
  have zNot : (0:ℝ)∉({x,y}:Finset ℝ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨nx.symm,ny.symm⟩
  have hull : nodalHull D=X*Q := by
    change D={0,x,y} at clock
    rw [clock,nodalHull,Finset.prod_insert zNot,Finset.prod_insert xNot,Finset.prod_singleton]
    simp only [map_zero,sub_zero,Q]
  have size : D.card=3 := M.rank_two_dormant_clocks_three strict ho f6 nonaligned noEigen
    escape (Or.inl living)
  have qed : Q.natDegree=2 := by
    dsimp only [Q]
    rw [natDegree_mul (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)]
    simp only [natDegree_X_sub_C]
  have q2 := qed.le
  have qn : Q≠0 := mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)
  have rz : (R*Q).eval x=0 := by simp [Q]
  refine small_factor_paid_moments_false (n:=3) (Or.inr rfl) cubic.le q2 T.nonzero qn rz ?_ forward
  intro k
  have h : X^(1+k.val)*(R*Q)=X^k.val*(R*nodalHull D) := by rw [hull,pow_add,pow_one]; ring
  rw [h]
  exact T.dormant_hull_moments ho k.val (by rw [size]; have hk:=k.isLt; omega)

/-- In the active-origin scalar ingress the quadratic quotient
is already impossible; only the cubic quotient can remain. This
uses the measured target root or dormant membership, not a new
constraint on physical row ordering. -/
theorem real_rank_two_active_quadratic_quotient_false {P : ℝ[X]} (pd : P.natDegree=2) (pn : P≠0)
    (D : Finset ℝ) (three : D.card=3) {x : ℝ} (root : P.eval x=0 ∨ x∈D)
    (forward : (primitive (X*P)).eval x=0)
    (moments : ∀ k : Fin 5,(primitive (X^(1+k.val)*(P*nodalHull D))).eval 1=0) : False := by
  have dd : (nodalHull D).natDegree≤5-2 := by rw [natDegree_nodalHull,three]
  have rz : (P*nodalHull D).eval x=0 := by
    rw [eval_mul]
    rcases root with h|h
    · rw [h,zero_mul]
    · rw [nodalHull_eval_of_mem h,mul_zero]
  exact small_factor_paid_moments_false (n:=2) (Or.inl rfl) pd.le dd pn
    (monic_nodalHull D).ne_zero rz moments forward

#print axioms CyclicActualHeadFrame.real_rank_two_quiet_living_cubic_false
#print axioms real_rank_two_active_quadratic_quotient_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
