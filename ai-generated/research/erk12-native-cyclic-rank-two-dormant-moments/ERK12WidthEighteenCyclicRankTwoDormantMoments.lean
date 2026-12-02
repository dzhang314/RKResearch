module

public import ERK12WidthEighteenCyclicRankTwoCensus
public import ERK12WidthEighteenCyclicDormantCubicHull
public import RKFormalPrimitiveMarkKernel

import Mathlib.Tactic.Ring

@[expose] public section

/-! # Three actual dormant living abscissae and the common quartic moment system -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Unless the original origin is both ordinary-raw and quiet,
the three original off-core quiet coordinates are exactly the
original dormant living sites. -/
theorem rank_two_dormant_sites_eq_quiet_off_core
    (origin : b 0≠0 ∨ firstSeed A b 0≠0) :
    originalCyclicDormantSites A b=originalCyclicQuietOffCoreSites A b := by
  ext i
  rw [mem_originalCyclicDormantSites,mem_originalCyclicQuietOffCoreSites]
  constructor
  · rintro ⟨bi,gi⟩
    exact ⟨gi,fun e=>bi ((cyclic_internal_null_weights_zero i).mp e).2.1⟩
  · rintro ⟨gi,ai⟩
    refine ⟨?_,gi⟩
    intro bi
    by_cases i0 : i=0
    · subst i
      exact origin.elim (fun h=>h bi) (fun h=>h gi)
    · exact ai ((cyclic_internal_null_weights_zero i).mpr ⟨i0,bi,gi⟩)

theorem CyclicActualHeadFrame.rank_two_dormant_clocks_three
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b 2 U w) (origin : b 0≠0 ∨ firstSeed A b 0≠0) :
    (originalCyclicDormantClocks A b).card=3 := by
  rw [M.dormant_clocks_card_eq_sites strict ho f6 nonaligned noEigen escape,
    rank_two_dormant_sites_eq_quiet_off_core origin]
  exact (M.rank_two_exact_physical_census strict ho f6 nonaligned noEigen escape).2.2

/-- The degree bounds of the original quartic trace pay exactly the
ordinary moments of its product with the actual dormant nodal hull.
Everything cancels before pooling any coefficients by clock. -/
theorem CyclicPaidQuarticHead.dormant_hull_moments
    (ho : HasOrder 12 A b) {w : Fin 18→K} {R H : K[X]}
    (T : CyclicPaidQuarticHead A b w R H)
    (k : ℕ) (pay : k+(originalCyclicDormantClocks A b).card≤7) :
    (primitive (X^k*(R*nodalHull (originalCyclicDormantClocks A b)))).eval 1=0 := by
  let S := originalCyclicDormantClocks A b
  let J := X^k*nodalHull S
  have degJ : J.natDegree≤7 :=
    (natDegree_mul_le_of_le (by rw [natDegree_X_pow] : (X^k:K[X]).natDegree≤k)
      (by rw [natDegree_nodalHull] : (nodalHull S).natDegree≤S.card)).trans pay
  have dR : (R*J).natDegree≤11 := natDegree_mul_le_of_le T.degree degJ
  have dH : (H*J).natDegree≤10 := natDegree_mul_le_of_le T.cubic degJ
  have ordinary : row b (evalNodes A (R*J))=(primitive (R*J)).eval 1 := by
    have z := probe_evalNodes ho (R*J) 0 (by omega)
    simpa only [probe,pow_zero,mul_one,one_mul] using z
  have residual := mem_annih.mp (reflectedStageRow_annih ho 10 0 (by decide)) _
    (evalNodes_mem_treeSpace A (H*J) dH)
  change row (firstSeed A b) (evalNodes A (H*J))=0 at residual
  have pointwise : row b (evalNodes A (R*J))=row (firstSeed A b) (evalNodes A (H*J)) := by
    simp only [row_apply,dotProduct,evalNodes_apply,eval_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases gi : firstSeed A b i=0
    · rw [gi,zero_mul]
      by_cases bi : b i=0
      · rw [bi,zero_mul]
      · have si : nodes A i∈S := Finset.mem_image.mpr
          ⟨i,(mem_originalCyclicDormantSites i).mpr ⟨bi,gi⟩,rfl⟩
        have j0 : J.eval (nodes A i)=0 := by
          change (X^k*nodalHull S).eval (nodes A i)=0
          rw [eval_mul,nodalHull_eval_of_mem si,mul_zero]
        rw [j0,mul_zero,mul_zero]
    · calc
        b i*(R.eval (nodes A i)*J.eval (nodes A i)) =
            (b i*w i)*J.eval (nodes A i) := by rw [T.trace i gi]; ring
        _ = (firstSeed A b i*H.eval (nodes A i))*J.eval (nodes A i) := by rw [T.weighted]
        _ = firstSeed A b i*(H.eval (nodes A i)*J.eval (nodes A i)) := by ring
  rw [show X^k*(R*nodalHull S)=R*J by dsimp [J]; ring]
  exact ordinary.symm.trans (pointwise.trans residual)

/-- When the actual product has the factor X, the five paid
moments force the scalar trace to have degree at least three.
The argument is a characteristic-zero Cauchy pairing. -/
theorem CyclicPaidQuarticHead.dormant_degree_at_least_three
    (ho : HasOrder 12 A b) {w : Fin 18→K} {R H : K[X]}
    (T : CyclicPaidQuarticHead A b w R H)
    (three : (originalCyclicDormantClocks A b).card=3)
    (originFactor : (X:K[X])∣R*nodalHull (originalCyclicDormantClocks A b)) :
    3≤R.natDegree := by
  let D := nodalHull (originalCyclicDormantClocks A b)
  obtain ⟨P,factor⟩ := originFactor
  change R*D=X*P at factor
  have pn : P≠0 := by
    intro h
    have np : R*D≠0 := mul_ne_zero T.nonzero (monic_nodalHull _).ne_zero
    exact np (by rw [factor,h,mul_zero])
  have degreeD : D.natDegree=3 := by rw [natDegree_nodalHull,three]
  by_contra! small
  have degree := congrArg Polynomial.natDegree factor
  rw [natDegree_mul T.nonzero (monic_nodalHull _).ne_zero,degreeD,natDegree_X_mul pn] at degree
  have pd : P.natDegree≤4 := by omega
  apply pn
  apply NativeMoments.primitive_shifted_marks_detect_at pd (z:=1) one_ne_zero 1
  intro k
  have h : X^(1+k.val)*P=X^k.val*(R*D) := by rw [factor,pow_add,pow_one]; ring
  rw [h]
  exact T.dormant_hull_moments ho k.val (by rw [three]; have := k.isLt; omega)

#print axioms rank_two_dormant_sites_eq_quiet_off_core
#print axioms CyclicActualHeadFrame.rank_two_dormant_clocks_three
#print axioms CyclicPaidQuarticHead.dormant_hull_moments
#print axioms CyclicPaidQuarticHead.dormant_degree_at_least_three

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
