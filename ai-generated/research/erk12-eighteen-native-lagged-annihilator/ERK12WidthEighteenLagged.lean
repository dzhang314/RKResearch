module
public import ERK12WidthEighteenRanks
public import RKCert.ReviewedNative.ReverseClockGain
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse Polynomial RKCert.Endpoint
open scoped Matrix

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem map_add_restricted_ker (U : Submodule K V) (T : V →ₗ[K] V) :
    finrank K (U.map T)+finrank K (U ⊓ LinearMap.ker T : Submodule K V)=finrank K U := by
  have h := (T.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,
    ← Submodule.finrank_map_subtype_eq U (LinearMap.ker (T.domRestrict U)),
    LinearMap.ker_domRestrict,Submodule.map_comap_subtype] at h
  exact h

/-- If the previous bank already advances into the present one,
advancing the present bank costs at most the previous dimension debit.
This is a rank bound on the actual small target, not on a full next flag. -/
theorem finrank_sup_map_lagged (U₀ U : Submodule K V) (T : V →ₗ[K] V)
    (past : U₀≤U) (paid : U₀.map T≤U) :
    finrank K (U ⊔ U.map T : Submodule K V)+finrank K U₀≤2*finrank K U := by
  have e₀ := map_add_restricted_ker U₀ T
  have e := map_add_restricted_ker U T
  have k := Submodule.finrank_mono (show U₀ ⊓ LinearMap.ker T ≤ U ⊓ LinearMap.ker T from
    inf_le_inf past le_rfl)
  have i := Submodule.finrank_mono (show U₀.map T ≤ U ⊓ U.map T from
    le_inf paid (Submodule.map_mono past))
  have z := Submodule.finrank_sup_add_finrank_inf_eq U (U.map T)
  omega

private theorem finrank_sup_single_le (U : Submodule K V) (u : V) :
    finrank K (U ⊔ K∙u : Submodule K V)≤finrank K U+1 := by
  by_cases inU : u∈U
  · have sub : K∙u≤U := (Submodule.span_singleton_le_iff_mem ..).mpr inU
    rw [sup_eq_left.mpr sub]
    omega
  · rw [Submodule.finrank_sup_span_singleton inU]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- At actual f₆=7, the full reverse annihilator cannot be clock
invariant. The proof is paid at original order twelve and makes no
zero-weight, distinct-clock, or reverse-order assumption. -/
theorem actual_great_six_reflected_annihilator_escape
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    ¬ (annih (treeSpace A 6)).map (diag (reflectedClock A))≤annih (treeSpace A 6) := by
  intro invariant
  obtain ⟨_,_,_,_,cap,ranks,_⟩ := exists_actual_great_six_terminal ha ho f6
  let U := annih (treeSpace A 6)
  let U₀ := back A b 3
  let T := mat A.transpose
  let S := U ⊔ U.map T
  let Z := S ⊔ K∙reflectedStageRow A b 5
  have past : U₀≤U :=
    (adjointFlag_le_succ (pairCredit A b) 3).trans cap.backFull.le
  have old : U₀.map T≤U :=
    (adjointFlag_transpose (pairCredit A b) 3).trans cap.backFull.le
  have narrow := finrank_sup_map_lagged U₀ U T past old
  change finrank K S+finrank K U₀≤2*finrank K U at narrow
  have rU : finrank K U=4 := by
    rw [show U=back A b 4 from cap.backFull.symm]
    exact ranks 4 (by decide)
  have rU₀ : finrank K U₀=3 := ranks 3 (by decide)
  have high : finrank K Z≤6 := by
    have extra := finrank_sup_single_le S (reflectedStageRow A b 5)
    change finrank K Z≤finrank K S+1 at extra
    omega
  have subS : S≤Z := le_sup_left
  have subU : U≤Z := le_sup_left.trans subS
  have moves (u : Fin 18→K) (hu : u∈U) : T u∈Z :=
    subS ((show U.map T≤S from le_sup_right) (Submodule.mem_map_of_mem hu))
  have credit : monomialCredit A b 4 ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change reflectedStageRow A b k.val∈Z
    by_cases e : k.val=5
    · rw [e]
      exact (show K∙reflectedStageRow A b 5≤Z from le_sup_right)
        (Submodule.mem_span_singleton_self _)
    · have bound : k.val≤4 := by have := k.isLt; omega
      have hc : reflectedStageRow A b k.val∈primitiveBack A b 4 :=
        adjointFlag_credit (monomialCredit A b) 3 (monomial_mem_credit 3 _ (by omega))
      rw [cap.primitiveFull] at hc
      exact subU hc
  have prim : primitiveBack A b 5 ≤ Z := by
    change (primitiveBack A b 4 ⊔ (primitiveBack A b 4).map T ⊔
      (primitiveBack A b 4).map (diag (reflectedClock A)) ⊔ monomialCredit A b 4)≤Z
    rw [cap.primitiveFull]
    exact sup_le (sup_le subS (invariant.trans subU)) credit
  have masks : MaskInvariant (reflectedClock A) U :=
    clock_mask_invariant (fun _ h=>invariant (Submodule.mem_map_of_mem h))
  have mass (u : Fin 18→K) (hu : u∈U) : ∑ i,u i=0 := by
    have h := mem_annih.mp hu _ (one_mem_treeSpace A 6)
    simpa only [row_apply,dotProduct,Pi.one_apply,mul_one] using h
  have test (P : K[X]) (pay : P.natDegree+1≤2*3) :
      T (weightedEval (reflectedClock A) b P) - weightedEval (reflectedClock A) b (primitive P) ∈ Z :=
    prim (reverse_primitive_next 4 P (by omega))
  have enough := reverse_failed_clock_blocks (r:=3) ho U masks mass (by decide)
  have gain := ordered_hermite_outgoing Fin.revPerm T (causal_transpose ha) (reflectedClock A) b U Z
    masks subU moves 3 enough test
  omega

/-- The same escape for the original clock C. The formation of the
reflected clock does not change the space of invariant banks. -/
theorem actual_great_six_annihilator_escape
    (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) :
    ¬ (annih (treeSpace A 6)).map (diag (nodes A))≤annih (treeSpace A 6) := by
  intro stable
  apply actual_great_six_reflected_annihilator_escape ha ho f6
  rintro _ ⟨u,hu,rfl⟩
  have e : diag (reflectedClock A) u = u-diag (nodes A) u := by
    ext i
    simp [diag_apply,reflectedClock,sub_mul]
  rw [e]
  exact (annih (treeSpace A 6)).sub_mem hu (stable (Submodule.mem_map_of_mem hu))

#print axioms finrank_sup_map_lagged
#print axioms actual_great_six_reflected_annihilator_escape
#print axioms actual_great_six_annihilator_escape

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
