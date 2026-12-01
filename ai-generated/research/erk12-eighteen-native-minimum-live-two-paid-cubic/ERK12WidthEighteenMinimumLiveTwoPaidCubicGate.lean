module
public import ERK12WidthEighteenMinimumLiveTwoSmallSupport
public import ERK12WidthEighteenMinimumLiveTwoJacobiHull

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.OneEscape
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- The only remaining scalar needed by the actual live-origin
two-unit chart. Native arithmetic may discharge it independently
of HasOrder, chronology, and the coefficient signs of the tableau. -/
def MinimumWeightXCubicOmittedLaw (K : Type*) [Field K] : Prop :=
  ∀ (Q : K[X]), Q.Monic → Q.natDegree=6 →
    (∀ k≤ 4,(primitive (X^(k+1)*Q)).eval 1=0) →
    ∀ (T : Finset K) (x : K), T.card=3 →
      (∀ a∈T,Q.eval a=0) → Q.eval x=0 → x≠0 → x∉T →
      ¬ ((primitive (X*nodalHull T)).eval x=0 ∧
        (primitive (X^2*nodalHull T)).eval x=0)

/-- The actual HasOrder chart provides both literal primitive
vanishings at a nonzero omitted root of the genuine X dX
orthogonal hull. Every selected root is a real physical h-read;
no chronology is imported from the scalar certificate. -/
theorem actual_minimum_live_two_false_of_weight_x_cubic_omitted
    [LinearOrder K] [IsStrictOrderedRing K]
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (origin : b 0≠0) (two : (minimumLivingUnit A b).card=2)
    (law : MinimumWeightXCubicOmittedLaw K) : False := by
  let Q := minimumLiveTwoJacobiHull A b
  let S := minimumLivingOffUnit A b
  let H := minimumLiveOffNonoriginActive A b
  let T := H.image (nodes A)
  obtain ⟨three,_⟩ := actual_minimum_live_two_remaining_active_support strict ho f6 last D F origin two
  obtain ⟨seven,_,injective,_⟩ := actual_minimum_live_origin_has_seven_scores strict ho f6 last D F origin two
  obtain ⟨mon,deg,roots,orth⟩ := actual_minimum_live_two_jacobi_hull strict ho f6 last D F origin two
  obtain ⟨i,iS,i0,iC,iH,earlier⟩ := actual_minimum_live_two_choose_early_silent_nonorigin strict ho f6 last D F
    origin two (by rw [three])
  have support (j : Fin 18) (hj : j∈H) : j≠0 ∧ j∈S ∧ quadraticSeed A b j≠0 :=
    (mem_minimumLiveOffNonoriginActive j).mp hj
  have tinj : Set.InjOn (nodes A) H := fun j jH l lH eq=>injective (support j jH).2.1 (support l lH).2.1 eq
  have cardT : T.card=3 := (Finset.card_image_of_injOn tinj).trans three
  have rootT (x : K) (hx : x∈T) : Q.eval x=0 := by
    obtain ⟨j,jH,rfl⟩ := Finset.mem_image.mp hx
    exact roots j (support j jH).2.1 (support j jH).1
  have omitRoot : nodes A i∉T := by
    intro yes
    obtain ⟨j,jH,eq⟩ := Finset.mem_image.mp yes
    have same : j=i := injective (support j jH).2.1 iS eq
    exact (support j jH).2.2 (by rwa [same])
  have paid (k : ℕ) (positive : 0< k) (ok : k≤ 2) :
      (primitive (X^k*nodalHull T)).eval (nodes A i)=0 := by
    let P : K[X] := X^k*nodalHull T
    have dP : P.natDegree≤ 5 := by
      change (X^k*nodalHull T).natDegree≤ 5
      have d := natDegree_mul_le (p:=(X:K[X])^k) (q:=nodalHull T)
      rw [natDegree_X_pow,natDegree_nodalHull,cardT] at d
      omega
    have val0 : P.eval 0=0 := by simp [P,zero_pow (Nat.ne_of_gt positive)]
    have kill (j : Fin 18) (jS : j∈S) (j0 : j≠0) (jH : quadraticSeed A b j≠0) :
        P.eval (nodes A j)=0 := by
      have inT : nodes A j∈T :=
        Finset.mem_image.mpr ⟨j,(mem_minimumLiveOffNonoriginActive j).mpr ⟨j0,jS,jH⟩,rfl⟩
      simp [P,nodalHull_eval_of_mem inT]
    exact actual_minimum_seven_score_early_primitive_zero strict ho f6 D F S seven injective
      (fun j jS=>((minimum_mem_living_off_unit j).mp jS).1)
      (fun j jS=>((minimum_mem_living_off_unit j).mp jS).2)
      iS earlier P dP val0 kill
  apply law Q mon deg orth T (nodes A i) cardT rootT (roots i iS i0) iC omitRoot
  exact ⟨by simpa only [pow_one] using paid 1 (by decide) (by decide),paid 2 (by decide) (by decide)⟩

#print axioms actual_minimum_live_two_false_of_weight_x_cubic_omitted

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
