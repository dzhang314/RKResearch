module
public import ERK12WidthEighteenMinimumLateRanks

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The lagged Hermite gain at an actually paid fourth adjoint flag.
Only the previous unit rank difference is used in the small target;
the fourth flag need not fill a numerical annihilator. -/
theorem actual_primitive_four_unit_step_not_clock_invariant {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder p A b)
    (pay : 6≤p)
    (jump : finrank K (primitiveBack A b 4)=finrank K (primitiveBack A b 3)+1) :
    ¬ (primitiveBack A b 4).map (diag (reflectedClock A))≤primitiveBack A b 4 := by
  classical
  intro inv
  let U := primitiveBack A b 4
  let V := primitiveBack A b 3
  change finrank K U=finrank K V+1 at jump
  let N := mat A.transpose
  let extra := reflectedStageRow A b 5
  let Z := U⊔U.map N⊔K∙extra
  have sub : V≤U := adjointFlag_le_succ _ 3
  have strictSub : V<U := by
    apply lt_of_le_of_ne sub
    intro eq
    rw [eq] at jump
    omega
  obtain ⟨w,wu,wv⟩ := Set.not_subset.mp (show ¬(U:Set (Fin s→K))⊆V from not_le_of_gt strictSub)
  have split : U=V⊔K∙w := by
    have inc : V⊔K∙w≤U := sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr wu)
    have dim := Submodule.finrank_sup_span_singleton wv
    exact (Submodule.eq_of_le_of_finrank_le inc (by omega)).symm
  have moved : U.map N≤U⊔K∙N w := by
    conv_lhs => rw [split,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    exact sup_le
      ((show V.map N≤U from adjointFlag_transpose _ 3).trans le_sup_left) le_sup_right
  have small : finrank K Z≤finrank K U+2 := by
    let J := U⊔K∙N w
    have iz : Z≤J⊔K∙extra := sup_le
      ((sup_le (show U≤J from le_sup_left) moved).trans le_sup_left) le_sup_right
    have r := Submodule.finrank_mono iz
    have dJ := Submodule.finrank_sup_add_finrank_inf_eq U (K∙N w)
    have dZ := Submodule.finrank_sup_add_finrank_inf_eq J (K∙extra)
    have short (v : Fin s→K) : finrank K (K∙v)≤1 :=
      (finrank_span_le_card ({v}:Set (Fin s→K))).trans (by simp)
    have nw := short (N w)
    have ex := short extra
    change finrank K J+_=_ at dJ
    omega
  have mass (v : Fin s→K) (hv : v∈U) : ∑ i,v i=0 := by
    have t := mem_annih.mp (primitiveBack_annih ho 0 4 pay hv) _ (one_mem_treeSpace A 0)
    simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using t
  have mask := clock_mask_invariant (fun _ hv=>inv (Submodule.mem_map_of_mem hv))
  have enough := reverse_failed_clock_blocks (r:=3) ho U mask mass (by omega)
  have uz : U≤Z := le_sup_left.trans le_sup_left
  have nz : U.map N≤Z := le_sup_right.trans le_sup_left
  have cred : monomialCredit A b 4≤Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    by_cases hk : k.val≤4
    · exact uz (adjointFlag_credit _ 3 (monomial_mem_credit 3 k.val (by omega)))
    · have k5 : k.val=5 := by have := k.isLt; omega
      change reflectedStageRow A b k.val∈Z
      rw [k5]
      exact (show K∙extra≤Z from le_sup_right) (Submodule.mem_span_singleton_self extra)
  have incl : primitiveBack A b 5≤Z :=
    sup_le (sup_le (sup_le uz nz) (inv.trans uz)) cred
  have residual (P : K[X]) (degree : P.natDegree+1≤2*3) :
      N (weightedEval (reflectedClock A) b P)-
        weightedEval (reflectedClock A) b (primitive P)∈Z :=
    incl (reverse_primitive_next 4 P (by omega))
  have big := ordered_hermite_outgoing Fin.revPerm N (causal_transpose strict)
    (reflectedClock A) b U Z mask uz (fun _ hu=>nz (Submodule.mem_map_of_mem hu)) 3 enough residual
  change finrank K U+3≤finrank K Z at big
  omega

/-- The actual stable minimum F6 chart has at least five active
reflected quadratic-seed labels. The quartic temporal band is not
replaced by the different, rank-five full grade-six annihilator. -/
theorem actual_minimum_stable_quadratic_seed_five_sites
    {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (stable : (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6) :
    5≤(weightedSites (reflectedClock A) (quadraticSeed A b)).card := by
  obtain ⟨t,last⟩ := exists_lastActive ho (by decide)
  have f := actual_minimum_stable_reverse_frame strict ho f6 stable last
  have r := actual_minimum_stable_late_ranks strict ho f6 stable
  have e3 := f.exactRanks 3 (by decide)
  have e4 := f.exactRanks 4 (by decide)
  have inv := actual_primitive_four_unit_step_not_clock_invariant strict ho (by decide)
    (by rw [←e4.2,←e3.2,e4.1,e3.1])
  by_contra! few
  have full := weightedBand_eq_range (reflectedClock A) (quadraticSeed A b) 4 (by omega)
  apply inv
  rw [←e4.2,r.backBand 4 (by decide),full]
  rintro _ ⟨v,hv,rfl⟩
  exact weighted_range_clock (reflectedClock A) (quadraticSeed A b) hv

#print axioms actual_primitive_four_unit_step_not_clock_invariant
#print axioms actual_minimum_stable_quadratic_seed_five_sites

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
