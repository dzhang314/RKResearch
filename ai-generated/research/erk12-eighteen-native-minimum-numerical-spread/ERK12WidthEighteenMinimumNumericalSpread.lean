module
public import ERK12WidthEighteenMinimumForwardFrame
public import ERK12WidthEighteenMinimumReverseClockGain

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def minimumNumericalSpread (A : Matrix (Fin 18) (Fin 18) K) : Submodule K (Fin 18→K) :=
  treeSpace A 6 ⊔ (treeSpace A 6).map (diag (nodes A))

/-- On the actual minimum sextic chart with stable pure sextic,
the numerical clock extension pays exactly its physical seventh
power. Full reverse noninvariance rules out a flat extension. -/
theorem actual_minimum_stable_F6_numerical_spread
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (stable : (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6) :
    minimumNumericalSpread A=treeSpace A 6 ⊔ K∙normTree A (clockTree 7) ∧
    finrank K (minimumNumericalSpread A)=14 := by
  let E := treeSpace A 6
  let C := diag (nodes A)
  let top := normTree A (clockTree 7)
  let Z := E ⊔ K∙top
  have inc : E≤Z := le_sup_left
  have power (j : ℕ) : C (normTree A (clockTree j))=normTree A (clockTree (j+1)) := by
    funext i
    simp only [C,normTree_clockTree,diag_apply,pow_succ']
  have memPower (j : ℕ) (hj : j≤6) : normTree A (clockTree j)∈E := by
    let i : Fin 7 := ⟨j,by omega⟩
    have h := coeffEval_mem_treeSpace A 6 (Pi.single i (1:K))
    rw [coeffEval_single] at h
    exact h
  have next : E.map C≤Z := by
    rintro _ ⟨v,hv,rfl⟩
    change v∈treeSpace A 6 at hv
    rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at hv
    obtain ⟨_,⟨p,rfl⟩,u,hu,rfl⟩ := Submodule.mem_sup.mp hv
    have pure : C u∈E := zeroSpace_le_treeSpace A 6 (stable (Submodule.mem_map_of_mem hu))
    rw [map_add]
    apply Z.add_mem ?_ (inc pure)
    rw [coeffEval_apply,map_sum]
    apply Z.sum_mem
    intro i _
    rw [map_smul,power]
    apply Z.smul_mem
    by_cases hi : i.val+1≤6
    · exact inc (memPower _ hi)
    · have ht : i.val+1=7 := by have := i.isLt; omega
      rw [ht]
      exact (show K∙top≤Z from le_sup_right) (Submodule.mem_span_singleton_self top)
  have topMem : top∈E.map C := by
    refine ⟨normTree A (clockTree 6),memPower _ le_rfl,?_⟩
    exact power 6
  have topAll : top∈minimumNumericalSpread A :=
    (show E.map C≤minimumNumericalSpread A from le_sup_right) topMem
  have same : minimumNumericalSpread A=Z :=
    le_antisymm (sup_le inc next)
      (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr topAll))
  have notFlat : ¬ E.map C≤E := by
    intro inv
    apply actual_minimum_E6_annihilator_not_clock_invariant strict ho f6
    apply annih_map_diag
    intro u hu
    change diag (reflectedClock A) u∈E
    have ref : diag (reflectedClock A) u=u-C u := by
      funext i
      simp only [C,diag_apply,Pi.sub_apply,reflectedClock,Pi.one_apply,sub_mul,one_mul]
    rw [ref]
    exact E.sub_mem hu (inv (Submodule.mem_map_of_mem hu))
  have off : top∉E := by
    intro h
    apply notFlat
    exact next.trans (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr h))
  have e : finrank K E=13 := by
    change WidthTreeRank A 6=13
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  refine ⟨same,?_⟩
  rw [same,show Z=E ⊔ K∙top from rfl,Submodule.finrank_sup_span_singleton off,e]

/-- The actual grade-seven pure part of the smaller numerical
clock extension still has at least eight dimensions. This is
a literal subspace intersection, not a polynomial alias claim. -/
theorem actual_minimum_stable_F6_spread_pure_intersection
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    (stable : (zeroSpace A 6).map (diag (nodes A))≤zeroSpace A 6) :
    8≤finrank K (minimumNumericalSpread A ⊓ zeroSpace A 7 : Submodule K (Fin 18→K)) := by
  let X := minimumNumericalSpread A
  let F := zeroSpace A 7
  have x : finrank K X=14 := (actual_minimum_stable_F6_numerical_spread strict ho f6 stable).2
  have f : 9≤finrank K F := actual_minimum_clock_stable_F6_gains_three strict ho f6 stable
  have xE : X≤treeSpace A 7 :=
    sup_le (treeSpace_mono A (by decide)) (Submodule.map_le_iff_le_comap.mpr (diag_treeSpace A 6))
  have sum := Submodule.finrank_mono (sup_le xE (zeroSpace_le_treeSpace A 7))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq X F
  have cap := backward_count strict ho 7 3 (by decide)
  change WidthTreeRank A 7+finrank K (back A b 0)+3≤18 at cap
  change finrank K (X⊔F : Submodule K (Fin 18→K))≤WidthTreeRank A 7 at sum
  change 8≤finrank K (X⊓F : Submodule K (Fin 18→K))
  omega

#print axioms actual_minimum_stable_F6_numerical_spread
#print axioms actual_minimum_stable_F6_spread_pure_intersection

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
