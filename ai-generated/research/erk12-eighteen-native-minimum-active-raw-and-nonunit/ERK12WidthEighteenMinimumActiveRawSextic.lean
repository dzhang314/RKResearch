module
public import ERK12WidthEighteenMinimumSilentRawCore
public import ERK12WidthEighteenMinimumInternalRawCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

section Generic
variable {K : Type*} [Field K] {s : ℕ}

/-- Double orthogonality internal to an actual coordinate mask.
The proof uses the nondegenerate literal restriction, not
positivity of an arbitrary restricted field pairing. -/
theorem ghost_restricted_double_annihilator {a : Fin s→K} {B : Submodule K (Fin s→K)}
    (sub : B≤ghostSpace a) :
    ghostSpace a⊓annih (ghostSpace a⊓annih B)=B := by
  let G := ghostSpace a
  let D := G⊓annih B
  let V := G⊓annih D
  have dim₁ := finrank_ghost_restricted_annihilator sub
  change finrank K D+finrank K B=finrank K G at dim₁
  have dim₂ := finrank_ghost_restricted_annihilator (show D≤G from inf_le_left)
  change finrank K V+finrank K D=finrank K G at dim₂
  have into : B≤V := by
    intro w hw
    refine Submodule.mem_inf.mpr ⟨sub hw,mem_annih.mpr ?_⟩
    intro v hv
    rw [row_apply,dotProduct_comm,←row_apply]
    exact mem_annih.mp (Submodule.mem_inf.mp hv).2 _ hw
  exact (Submodule.eq_of_le_of_finrank_le into (by omega)).symm

end Generic

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

theorem minimum_internal_coordinate_in_mask {i : Fin 18}
    (i0 : i≠0) (bi : b i=0) :
    coordinate (K:=K) i∈ghostSpace (minimumInternalMaskWeights b) := by
  apply mem_ghostSpace.mpr
  intro j
  by_cases equal : j=i
  · subst j
    simp [minimumInternalMaskWeights,i0,bi]
  · simp [coordinate,Pi.single_apply,equal,Ne.symm equal]

/-- Every one of the original six-or-more raw active marks can
actually be observed by a genuine anchored raw sextic. -/
theorem actual_minimum_raw_active_coordinate_has_sextic
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (F : MinimumDelayedVisibleGrowth A b t) {i : Fin 18}
    (hActive : minimumInternalH A b i≠0) :
    ∃ v∈(zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K)),v i≠0 := by
  let y := reflectedClock A
  let h := minimumInternalH A b
  let a := minimumInternalMaskWeights b
  let B := weightedBand y h 4
  let G := ghostSpace a
  let V := G⊓annih B
  have eq : (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))=V :=
    actual_minimum_internal_raw_six_kernel strict ho F
  rw [eq]
  by_contra! all
  obtain ⟨i0,bi,_⟩ := minimum_internal_h_active hActive
  have sub : B≤G := by
    change weightedBand (reflectedClock A) (minimumInternalH A b) 4≤G
    rw [←actual_minimum_delayed_internal_annihilator_mask F]
    rintro _ ⟨u,_,rfl⟩
    exact ghost_axis_mask_image_is_raw a u
  have z : coordinate (K:=K) i∈G⊓annih V := by
    refine Submodule.mem_inf.mpr ⟨minimum_internal_coordinate_in_mask i0 bi,mem_annih.mpr ?_⟩
    intro v hv
    rw [row_apply,dotProduct_comm,←row_apply,row_coordinate]
    exact all v hv
  have full : G⊓annih V=B := ghost_restricted_double_annihilator sub
  rw [full] at z
  obtain ⟨P,degree,poly⟩ := mem_weightedBand.mp z
  let S := (weightedSites y h).erase (y i)
  have raw := (actual_minimum_delayed_visible_internal_raw_census strict ho f6 F).2
  change 6≤(weightedSites y h).card at raw
  have er := Finset.pred_card_le_card_erase (s:=weightedSites y h) (a:=y i)
  have enough : 4≤S.card := by change _≤S.card at er; omega
  have zero : P=0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    · exact degree.trans_le (by exact_mod_cast enough)
    · intro x got
      obtain ⟨no,inGrid⟩ := Finset.mem_erase.mp got
      obtain ⟨j,hj,label⟩ := mem_weightedSites.mp inGrid
      have diff : j≠i := fun e=>no (e ▸ label.symm)
      have test := congrFun poly j
      change weightedEval y h P j = coordinate (K:=K) i j at test
      change y j=x at label
      rw [weightedEval_apply,label,show coordinate (K:=K) i j=0 by
        simp [coordinate,Pi.single_apply,diff,Ne.symm diff]] at test
      exact (mul_eq_zero.mp test).resolve_right hj
  have unit := congrFun poly i
  change weightedEval y h P i=coordinate (K:=K) i i at unit
  rw [zero,map_zero,Pi.zero_apply,show coordinate (K:=K) i i=1 by simp [coordinate]] at unit
  exact zero_ne_one unit

#print axioms ghost_restricted_double_annihilator
#print axioms actual_minimum_raw_active_coordinate_has_sextic

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
