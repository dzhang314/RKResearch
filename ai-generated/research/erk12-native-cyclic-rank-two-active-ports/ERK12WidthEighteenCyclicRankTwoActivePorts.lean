module

public import ERK12WidthEighteenCyclicRankTwoFirstZero
public import ERK12WidthEighteenCyclicRankTwoDormantMoments

import Mathlib.Tactic.Ring

@[expose] public section

/-! # The actual first two primitive marks for an active original origin -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- In the active original origin case both actual forward marks
at the first off-core head zero apply to the scalar trace. The root
target either belongs to the true dormant clocks or is a root of
the trace after the removable factor X. -/
theorem CyclicActualHeadFrame.rank_two_active_origin_scalar_ports
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) (active0 : firstSeed A b 0≠0)
    {R H : K[X]} (T : CyclicPaidQuarticHead A b w R H) :
    ∃ (x : K) (P : K[X]), x≠0 ∧ P≠0 ∧ (P.natDegree=2 ∨ P.natDegree=3) ∧
      R=X*P ∧ (originalCyclicDormantClocks A b).card=3 ∧
      (P.eval x=0 ∨ x∈originalCyclicDormantClocks A b) ∧
      (primitive (X*P)).eval x=0 ∧ (primitive (X^2*P)).eval x=0 ∧
      ∀ k : Fin 5,
        (primitive (X^(1+k.val)*(P*nodalHull (originalCyclicDormantClocks A b)))).eval 1=0 := by
  have three := M.rank_two_dormant_clocks_three strict ho f6 nonaligned noEigen escape
    (Or.inr active0)
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  have w0 : w 0=0 := origin_zeroSpace strict 4 T.quartic
  have iz := T.trace 0 active0
  rw [c0,w0] at iz
  have r0 : R.eval 0=0 := iz.symm
  have divisor : (X:K[X])∣R := by rw [X_dvd_iff,coeff_zero_eq_eval_zero,r0]
  obtain ⟨P,fac⟩ := divisor
  have pn : P≠0 := fun z=>T.nonzero (by rw [fac,z,mul_zero])
  let D := originalCyclicDormantClocks A b
  have xprod : (X:K[X])∣R*nodalHull D := ⟨P*nodalHull D,by rw [fac,mul_assoc]⟩
  have lo := T.dormant_degree_at_least_three ho three xprod
  have hi := T.degree
  rw [fac,natDegree_X_mul pn] at lo hi
  have degree : P.natDegree=2 ∨ P.natDegree=3 := by omega
  obtain ⟨j,J⟩ := M.rank_two_first_head_zero strict ho f6 nonaligned noEigen escape T
  let x := nodes A j
  have rootOr : P.eval x=0 ∨ x∈D := by
    by_cases act : firstSeed A b j=0
    · have live : b j≠0 :=
        fun z=>J.offCore ((cyclic_internal_null_weights_zero j).mpr ⟨J.nonorigin,z,act⟩)
      exact Or.inr (Finset.mem_image.mpr ⟨j,(mem_originalCyclicDormantSites j).mpr ⟨live,act⟩,rfl⟩)
    · apply Or.inl
      have eq := T.trace j act
      rw [J.zeroHead,fac,eval_mul,eval_X] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left J.nonzeroClock
  have uni := J.unshifted r0
  have adv := J.forward
  rw [fac] at uni adv
  rw [←mul_assoc,←pow_two] at adv
  refine ⟨x,P,J.nonzeroClock,pn,degree,fac,three,rootOr,uni,adv,?_⟩
  intro k
  have h : X^(1+k.val)*(P*nodalHull D)=X^k.val*(R*nodalHull D) := by
    rw [pow_add,pow_one,fac]
    ring
  rw [h]
  exact T.dormant_hull_moments ho k.val (by rw [three]; have := k.isLt; omega)

#print axioms CyclicActualHeadFrame.rank_two_active_origin_scalar_ports

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
