module
public import ERK12WidthEighteenMinimumLiveOriginSevenScores
public import ERK12WidthEighteenMinimumUnitPairCancellation

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.OneEscape
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

def minimumLiveTwoJacobiHull (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→ K) : K[X] :=
  nodalHull (((minimumLivingOffUnit A b).erase 0).image (nodes A))

/-- The six nonorigin living nonunit scores of the actual
two-peer chart give the monic weight-X Jacobi pencil hull.
The exact five moments use only original ordinary order and
the cancelling pair of physical unit weights. -/
theorem actual_minimum_live_two_jacobi_hull
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0) (two : (minimumLivingUnit A b).card=2) :
    let Q := minimumLiveTwoJacobiHull A b
    Q.Monic ∧ Q.natDegree=6 ∧
      (∀ i∈minimumLivingOffUnit A b,i≠0 → Q.eval (nodes A i)=0) ∧
      (∀ k≤ 4,(primitive (X^(k+1)*Q)).eval 1=0) := by
  dsimp only
  let S := minimumLivingOffUnit A b
  let Z := (S.erase 0).image (nodes A)
  let Q := minimumLiveTwoJacobiHull A b
  obtain ⟨seven,atZero,inj,_⟩ := actual_minimum_live_origin_has_seven_scores strict ho f6 last D F origin two
  have zs : Z.card=6 := by
    change ((S.erase 0).image (nodes A)).card=6
    rw [Finset.card_image_of_injOn (Set.InjOn.mono (show ↑(S.erase 0)⊆(↑S:Set (Fin 18)) from
      fun _ h=>(Finset.mem_erase.mp h).2) inj),Finset.card_erase_of_mem (show (0:Fin 18)∈S from atZero),
      show S.card=7 from seven]
  have monic : Q.Monic := monic_nodalHull Z
  have deg : Q.natDegree=6 := (natDegree_nodalHull Z).trans zs
  have roots (i : Fin 18) (iS : i∈S) (nz : i≠0) : Q.eval (nodes A i)=0 :=
    nodalHull_eval_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨nz,iS⟩,rfl⟩ : nodes A i∈Z)
  refine ⟨monic,deg,roots,?_⟩
  intro k paid
  obtain ⟨j,jt,_,cj,peers,cancel,_,_⟩ := actual_minimum_visible_two_unit_pair_cancellation ho last D F two
  let c := nodes A
  let term : Fin 18→ K := fun i=>b i*c i^(k+1)*Q.eval (c i)
  have tSum : (∑ i,term i)=term t+term j := by
    have covered : (∑ i ∈ ({t,j}:Finset (Fin 18)),term i)=∑ i,term i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ away
      by_cases raw : b i=0
      · simp [term,raw]
      · by_cases unit : c i=1
        · exact (away (peers ▸ ((minimum_mem_living_unit i).mpr ⟨raw,unit⟩))).elim
        · have iS : i∈S := (minimum_mem_living_off_unit i).mpr ⟨raw,unit⟩
          by_cases at0 : i=0
          · rw [at0]
            simp [term,c,minimum_strict_origin_clock_zero strict]
          · exact mul_eq_zero.mpr (Or.inr (roots i iS at0))
    rw [Finset.sum_insert (by simp [Ne.symm (ne_of_lt jt)]),Finset.sum_singleton] at covered
    exact covered.symm
  have vanish : ∑ i,term i=0 := by
    rw [tSum]
    change b t*c t^(k+1)*Q.eval (c t)+b j*c j^(k+1)*Q.eval (c j)=0
    rw [show c t=1 from D.terminalUnit,show c j=1 from cj,one_pow,mul_one,mul_one,
      ←add_mul,cancel,zero_mul]
  have pay := probe_evalNodes ho Q (k+1) (by rw [deg];omega)
  change (∑ i,term i)=(primitive (X^(k+1)*Q)).eval 1 at pay
  exact pay.symm.trans vanish

#print axioms actual_minimum_live_two_jacobi_hull

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
