module
public import ERK12WidthEighteenMinimumLiveOriginSevenScores
public import RKCert.NodalPrimitive

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

def minimumLiveThreeUnitHull (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→ K) : K[X] :=
  nodalHull (((minimumLivingOffUnit A b).erase 0).image (nodes A))

/-- Three true unit peers force six distinct original off-unit
living clocks, including the original live numerical origin. -/
theorem actual_minimum_three_unit_six_offunit_sites
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3) :
    let S := minimumLivingOffUnit A b
    b 0≠0 ∧ (0:Fin 18)∈S ∧ S.card=6 ∧ Set.InjOn (nodes A) S := by
  dsimp only
  obtain ⟨inj,cases⟩ := actual_minimum_delayed_visible_living_census strict ho f6 last D F
  have origin_and_six : b 0≠0 ∧ (minimumLivingOffUnit A b).card=6 := by
    rcases cases with ⟨_,_,two⟩|⟨live,small|big⟩
    · omega
    · exact ⟨live,small.1⟩
    · have two := big.2
      omega
  have c0 := minimum_strict_origin_clock_zero strict
  have off : nodes A 0≠1 := by rw [c0]; exact zero_ne_one
  exact ⟨origin_and_six.1,(minimum_mem_living_off_unit 0).mpr ⟨origin_and_six.1,off⟩,
    origin_and_six.2,inj⟩

/-- Five original quadrature moments characterize the nonorigin
off-unit nodal hull for the actual three-unit chart. Numerical
zero is covered by X and numerical one by (1−X); no subset
weights are normalized or replaced to obtain this payment. -/
theorem actual_minimum_three_unit_hull_moments
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (three : (minimumLivingUnit A b).card=3) :
    let Q := minimumLiveThreeUnitHull A b
    Q.Monic ∧ Q.natDegree=5 ∧
      (∀ i∈minimumLivingOffUnit A b,i≠0 → Q.eval (nodes A i)=0) ∧
      (∀ k≤ 4,(primitive (X^k*((1-X)*(X*Q)))).eval 1=0) := by
  dsimp only
  let S := minimumLivingOffUnit A b
  let Z := (S.erase 0).image (nodes A)
  let Q := minimumLiveThreeUnitHull A b
  obtain ⟨_,atZero,six,inj⟩ := actual_minimum_three_unit_six_offunit_sites strict ho f6 last D F three
  have z5 : Z.card=5 := by
    change ((S.erase 0).image (nodes A)).card=5
    rw [Finset.card_image_of_injOn (Set.InjOn.mono (show ↑(S.erase 0)⊆(↑S:Set (Fin 18)) from
      fun _ h=>(Finset.mem_erase.mp h).2) inj),Finset.card_erase_of_mem (show (0:Fin 18)∈S from atZero),
      show S.card=6 from six]
  have mon : Q.Monic := monic_nodalHull Z
  have deg : Q.natDegree=5 := (natDegree_nodalHull Z).trans z5
  have root (i : Fin 18) (iS : i∈S) (ne0 : i≠0) : Q.eval (nodes A i)=0 :=
    nodalHull_eval_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨ne0,iS⟩,rfl⟩ : nodes A i∈Z)
  refine ⟨mon,deg,root,?_⟩
  intro k paid
  let P : K[X] := (1-X)*(X*Q)
  have dP : P.natDegree≤ 7 := by
    have oneDeg : (1-X:K[X]).natDegree≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact natDegree_mul_le_of_le oneDeg
      (natDegree_mul_le_of_le (by simp : (X:K[X]).natDegree≤ 1) deg.le)
  have raw := probe_evalNodes ho P k (by omega)
  have nil : probe A b k (evalNodes A P)=0 := by
    rw [probe,row_apply,dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    rw [evalNodes_apply]
    by_cases bi : b i=0
    · rw [bi,zero_mul,zero_mul]
    · have z : P.eval (nodes A i)=0 := by
        by_cases one : nodes A i=1
        · simp [P,one]
        · by_cases zero : i=0
          · rw [zero,minimum_strict_origin_clock_zero strict]
            simp [P]
          · have iS : i∈S := (minimum_mem_living_off_unit i).mpr ⟨bi,one⟩
            simp [P,root i iS zero]
      rw [z,mul_zero]
  exact raw.symm.trans nil

#print axioms actual_minimum_three_unit_six_offunit_sites
#print axioms actual_minimum_three_unit_hull_moments

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
