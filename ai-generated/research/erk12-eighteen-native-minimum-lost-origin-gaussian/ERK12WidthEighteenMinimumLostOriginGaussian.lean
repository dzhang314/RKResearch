module
public import ERK12WidthEighteenMinimumLostOrigin
public import ERK12WidthEighteenMinimumLivingCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The actual six living nonunit clocks in the lost-origin minimum
chart are exactly the roots of the fixed degree-six shifted Legendre
polynomial. No Gaussian grid is presumed in the actual wrappers. -/
theorem actual_minimum_lost_origin_gaussian_grid
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (originRaw : b 0=0) :
    (minimumLivingOffUnit A b).card=6 ∧
    ∀ x : K,(minimumLegendreSix K).eval x=0 ↔
      x∈(minimumLivingOffUnit A b).image (nodes A) := by
  classical
  let O := minimumLivingOffUnit A b
  let S := O.image (nodes A)
  let P := minimumLegendreSix K
  obtain ⟨inj,cases⟩ := actual_minimum_delayed_visible_living_census strict ho f6 last D F
  have o6 : O.card=6 := by
    rcases cases with z|z
    · exact z.2.1
    · exact (z.1 originRaw).elim
  have s6 : S.card=6 := (Finset.card_image_of_injOn inj).trans o6
  obtain ⟨v,raw,_,_,pure⟩ := actual_minimum_lost_origin_has_legendre_model strict ho f6 F originRaw
  have atRoot (x : K) (hx : x∈S) : P.eval x=0 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨live,off⟩ := Finset.mem_filter.mp hi
    have bi : b i≠0 := mem_physicalLivingSites.mp live
    have v0 : v i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left bi
    have z := F.pure_off_unit pure bi off
    simp only [Pi.sub_apply,evalNodes_apply,v0,zero_sub,neg_eq_zero] at z
    exact z
  refine ⟨o6,fun x=>⟨?_,atRoot x⟩⟩
  intro root
  change P.eval x=0 at root
  change x∈S
  by_contra outside
  let Q := insert x S
  have seven : Q.card=7 := by
    change (insert x S).card=7
    rw [Finset.card_insert_of_notMem outside,s6]
  have deg : P.degree<(Q.card:WithBot ℕ) := by
    change (minimumLegendreSix K).degree<(Q.card:WithBot ℕ)
    rw [degree_eq_natDegree minimum_legendre_six_nonzero,seven]
    exact_mod_cast Nat.lt_succ_of_le (minimum_legendre_six_nat_degree_le (K:=K))
  apply minimum_legendre_six_nonzero (K:=K)
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero Q deg
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl|other
  · exact root
  · exact atRoot p other

#print axioms actual_minimum_lost_origin_gaussian_grid

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
