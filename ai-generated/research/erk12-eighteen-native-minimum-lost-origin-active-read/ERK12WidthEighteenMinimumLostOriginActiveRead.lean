module
public import ERK12WidthEighteenMinimumSevenScoreLift
public import ERK12WidthEighteenMinimumLostOriginGaussian
public import ERK12WidthEighteenMinimumCubicCore
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The separate fixed-grid arithmetic statement. It is not a
premise about an unknown RK coefficient or an early-stage model. -/
def LegendreSixOmittedPrimitiveLaw (K : Type*) [Field K] : Prop :=
  ∀ (T : Finset K) (x : K),
    T.card≤4 → (∀ a∈T,(minimumLegendreSix K).eval a=0) →
    (minimumLegendreSix K).eval x=0 → x∉T →
    (primitive (X*nodalHull T)).eval x≠0

/-- Original strict stage read: the mask clears every predecessor
of the earliest silent living score, even if the physical order of
the real Gaussian labels is completely permuted. -/
theorem actual_lost_origin_four_living_h_sites_of_omitted_law
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (lost : b 0=0) (law : LegendreSixOmittedPrimitiveLaw K) :
    ∃ S : Finset K,4≤S.card ∧
      ∀ a∈S,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
        reflectedClock A i=a := by
  classical
  let c := nodes A
  let h := quadraticSeed A b
  let O := minimumLivingOffUnit A b
  let Aset := O.filter (fun i=>h i≠0)
  let Bset := O.filter (fun i=>h i=0)
  obtain ⟨o6,grid⟩ := actual_minimum_lost_origin_gaussian_grid strict ho f6 last D F lost
  have injective := (actual_minimum_delayed_visible_living_census strict ho f6 last D F).1
  have live (i : Fin 18) (io : i∈O) : b i≠0 := mem_physicalLivingSites.mp (Finset.mem_filter.mp io).1
  have off (i : Fin 18) (io : i∈O) : c i≠1 := (Finset.mem_filter.mp io).2
  have root (i : Fin 18) (io : i∈O) : (minimumLegendreSix K).eval (c i)=0 :=
    (grid (c i)).mpr (Finset.mem_image.mpr ⟨i,io,rfl⟩)
  have c0 : c (0:Fin 18)=0 := by
    have a0 (i : Fin 18) : A 0 i=0 := strict 0 i (Fin.zero_le i)
    simp [c,nodes,Matrix.mulVec,dotProduct,a0]
  have rootNz (i : Fin 18) (io : i∈O) : c i≠0 := by
    intro z
    have p := root i io
    rw [z,minimum_legendre_six_eval] at p
    norm_num at p
  have many : 4≤Aset.card := by
    by_contra! few
    have total : Aset.card+Bset.card=O.card := by
      simpa only [Aset,Bset,not_not] using
        (Finset.card_filter_add_card_filter_not (s:=O) (fun i=>h i≠0))
    have bPos : 0<Bset.card := by change O.card=6 at o6; omega
    have bLive := Finset.card_pos.mp bPos
    let x := Bset.min' bLive
    have xIn : x∈Bset := Finset.min'_mem _ _
    have xo : x∈O := (Finset.mem_filter.mp xIn).1
    have xSilent : h x=0 := (Finset.mem_filter.mp xIn).2
    let T := Aset.image c
    have fewT : T.card≤4 := Finset.card_image_le.trans (show Aset.card≤4 by omega)
    have allRoots (a : K) (ha : a∈T) : (minimumLegendreSix K).eval a=0 := by
      obtain ⟨j,ja,rfl⟩ := Finset.mem_image.mp ha
      exact root j (Finset.mem_filter.mp ja).1
    have omitted : c x∉T := by
      intro mem
      obtain ⟨j,jA,jx⟩ := Finset.mem_image.mp mem
      obtain ⟨jo,jActive⟩ := Finset.mem_filter.mp jA
      have eq : j=x := injective jo xo jx
      apply jActive
      rwa [eq]
    let P : K[X] := X*nodalHull T
    have dP : P.natDegree≤5 := by
      change (X*nodalHull T).natDegree≤5
      rw [natDegree_X_mul (monic_nodalHull T).ne_zero,natDegree_nodalHull]
      omega
    let S := insert (0:Fin 18) O
    have zeroNot : (0:Fin 18)∉O := fun h0=>live 0 h0 lost
    have seven : S.card=7 := by
      change (insert (0:Fin 18) O).card=7
      rw [Finset.card_insert_of_notMem zeroNot,show O.card=6 from o6]
    have SInj : Set.InjOn c S := by
      intro i ii j jj same
      change i∈insert (0:Fin 18) O at ii
      change j∈insert (0:Fin 18) O at jj
      rcases Finset.mem_insert.mp ii with rfl|io <;> rcases Finset.mem_insert.mp jj with rfl|jo
      · rfl
      · exact (rootNz j jo (same.symm.trans c0)).elim
      · exact (rootNz i io (same.trans c0)).elim
      · exact injective io jo same
    have Srole (i : Fin 18) (hi : i∈S) : b i≠0 ∨ i=0 := by
      rcases Finset.mem_insert.mp hi with e|io
      · exact Or.inr e
      · exact Or.inl (live i io)
    have SOff (i : Fin 18) (hi : i∈S) : c i≠1 := by
      rcases Finset.mem_insert.mp hi with e|io
      · rw [e,c0]
        exact zero_ne_one
      · exact off i io
    have Pv (i : Fin 18) (hi : i∈S) (active : h i≠0) : P.eval (c i)=0 := by
      rcases Finset.mem_insert.mp hi with e|io
      · rw [e,c0]
        simp [P]
      · have inT : c i∈T := Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨io,active⟩,rfl⟩
        simp [P,nodalHull_eval_of_mem inT]
    obtain ⟨vE,vF⟩ := actual_minimum_seven_scores_lift_masked_quintic strict ho f6 D F
      S seven SInj Srole SOff P dP Pv
    let v := scorePad S (evalNodes A P)
    have before (i : Fin 18) (prior : i.val<x.val) : v i=0 := by
      change scorePad S (evalNodes A P) i=0
      by_cases keep : i∈S
      · rw [score_pad_at,ite_eq_left keep,evalNodes_apply]
        change P.eval (c i)=0
        rcases Finset.mem_insert.mp keep with e|io
        · rw [e,c0]
          simp [P]
        · have active : h i≠0 := by
            intro zero
            have ib : i∈Bset := Finset.mem_filter.mpr ⟨io,zero⟩
            exact (not_lt_of_ge (Finset.min'_le Bset i ib)) prior
          exact Pv i keep active
      · rw [score_pad_at,ite_eq_right keep]
    have Av0 : mat A v x=0 := causal_mat strict x v before
    have adv := mat_zeroSpace_charZero A 5 vF
    have defect := primitive_defect A P dP
    have both := (zeroSpace A 6).add_mem adv defect
    change mat A (v-evalNodes A P)+(mat A (evalNodes A P)-evalNodes A (primitive P))∈zeroSpace A 6 at both
    rw [map_sub,sub_add_sub_cancel] at both
    have atX := F.pure_off_unit both (live x xo) (off x xo)
    change mat A v x-(primitive P).eval (c x)=0 at atX
    rw [Av0,zero_sub,neg_eq_zero] at atX
    exact law T (c x) fewT allRoots (root x xo) omitted atX
  let Y := reflectedClock A
  have headInj : Set.InjOn Y Aset := by
    intro i hi j hj eq
    have io : i∈O := (Finset.mem_filter.mp hi).1
    have jo : j∈O := (Finset.mem_filter.mp hj).1
    apply injective io jo
    change (1:K)-c i=1-c j at eq
    calc
      c i = 1-(1-c i) := (sub_sub_cancel _ _).symm
      _ = 1-(1-c j) := by rw [eq]
      _ = c j := sub_sub_cancel _ _
  refine ⟨Aset.image Y,?_ ,?_⟩
  · rw [Finset.card_image_of_injOn headInj]
    exact many
  · intro a ha
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp ha
    obtain ⟨io,active⟩ := Finset.mem_filter.mp hi
    exact ⟨i,live i io,off i io,active,eq⟩

/-- The actual low-cubic endpoint once the independently checked
fixed-grid primitive gate is supplied. -/
theorem actual_lost_origin_cubic_core_of_omitted_law
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (lost : b 0=0) (law : LegendreSixOmittedPrimitiveLaw K)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w) :
    zeroSpace A 3≤U ∧ r≤3 := by
  obtain ⟨S,four,marks⟩ := actual_lost_origin_four_living_h_sites_of_omitted_law strict ho f6 last D F lost law
  exact actual_minimum_four_off_unit_marks_force_cubic_core strict ho D F Head S four marks

#print axioms actual_lost_origin_four_living_h_sites_of_omitted_law
#print axioms actual_lost_origin_cubic_core_of_omitted_law

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
