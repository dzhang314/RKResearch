module
public import ERKNativeLiteralSixFourthTap
public import ERK12WidthEighteenMinimumProtectedAligned
public import ERK12WidthEighteenMinimumDelayedVisibleKernel
public import ERK12WidthEighteenScoreSupportMask
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK11PaidPrefix ERK11BudgetFive RKCert.Endpoint
open scoped Matrix Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- At minimum original sextic rank, the true E6 contains some
nonzero vector supported on the final six and seen in their first
five rows. The one living weighted line rules out a false
terminal-only solution; no numerical tail distinctness is needed. -/
theorem actual_minimum_literal_six_has_exterior_seed
    (strict : ∀ i k, i ≤ k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (P : MinimumProtectedAligned A b t) (F : MinimumDelayedVisibleGrowth A b t) :
    ∃ v : Fin 18→ K, v∈treeSpace A 6 ∧ LateAt 12 v ∧
      ∃ i : Fin 6, i.val < 5 ∧ literalTailSix 12 v i≠0 := by
  let S := Finset.Ici (12:Fin 18)
  let E := treeSpace A 6
  let M := scoreSpace K S
  let V := M⊓E
  have six : S.card=6 := by
    change (Finset.Ici (12:Fin 18)).card=6
    rw [Fin.card_Ici] <;> decide
  have ms : finrank K M=6 := (score_space_rank (K:=K) S).trans six
  have e13 : finrank K E=13 := by
    change WidthTreeRank A 6=13
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have cap : finrank K (M⊔E : Submodule K (Fin 18→ K))≤ 18 := by
    have d := Submodule.finrank_mono (show M⊔E≤ (⊤ : Submodule K (Fin 18→ K)) from le_top)
    rwa [finrank_top,Module.finrank_fin_fun] at d
  have dims := Submodule.finrank_sup_add_finrank_inf_eq M E
  change finrank K (M⊔E : Submodule K (Fin 18→ K))+finrank K V=finrank K M+finrank K E at dims
  have nb : V≠⊥ := by
    intro eq
    rw [eq,finrank_bot] at dims
    omega
  obtain ⟨v,vV,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  obtain ⟨vM,vE⟩ := Submodule.mem_inf.mp vV
  have late : LateAt 12 v := by
    intro i earlier
    apply mem_score_space.mp vM i
    intro inS
    have ge : (12:Fin 18)≤ i := Finset.mem_Ici.mp inS
    change (12:ℕ)≤ i.val at ge
    omega
  refine ⟨v,vE,late,?_⟩
  by_contra! none
  have only (i : Fin 18) (ne : i≠Fin.last 17) : v i=0 := by
    by_cases earlier : i.val < 12
    · exact late i earlier
    · have notEnd : i.val≠17 := fun e=>ne (Fin.ext e)
      have upper := i.isLt
      let j : Fin 6 := ⟨i.val-12,by omega⟩
      have small : j.val < 5 := by change i.val-12< 5;omega
      have equal : Fin.natAdd 12 j=i := by
        apply Fin.ext
        change 12+(i.val-12)=i.val
        omega
      have zero := none j small
      change v (Fin.natAdd 12 j)=0 at zero
      rwa [equal] at zero
  let L := (zeroSpace A 5).map (diag b)
  have ln : L≠⊥ := by
    intro same
    have d := F.weightedRank
    change finrank K L=1 at d
    rw [same,finrank_bot] at d
    omega
  obtain ⟨l,lL,lNZ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ln
  have lt : l (Fin.last 17)≠0 := by
    intro z
    exact lNZ (F.weightedTerminal l lL (by rw [P.lastPhysical]; exact z))
  have test := mem_annih.mp (paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) lL) v vE
  have single : row l v=l (Fin.last 17)*v (Fin.last 17) := by
    rw [row_apply,dotProduct]
    exact Finset.sum_eq_single _ (fun i _ ni=>by rw [only i ni,mul_zero]) (by simp)
  rw [single] at test
  have zeroAt : v (Fin.last 17)=0 := (mul_eq_zero.mp test).resolve_left lt
  apply nz
  funext i
  by_cases eq : i=Fin.last 17
  · rw [eq]
    exact zeroAt
  · exact only i eq

#print axioms actual_minimum_literal_six_has_exterior_seed

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
