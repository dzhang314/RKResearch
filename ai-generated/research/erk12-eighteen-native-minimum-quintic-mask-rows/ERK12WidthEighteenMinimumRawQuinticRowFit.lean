module
public import ERK12WidthEighteenMinimumRawQuinticBand
public import ERK12WidthEighteenMinimumActiveRawSextic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial Module RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- Each actual row annihilating E5 has a single degree-at-most-four
multiplier of h on the original nine internal zero-weight rows.
The physical origin is not included. This is a literal row fit,
not a rank interpolation selected on some of those rows. -/
theorem actual_minimum_quintic_annihilator_raw_fit
    (strict : ∀ i k,i ≤ k → A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    {Lm : Fin 18→ K} (input : Lm∈annih (treeSpace A 5)) :
    ∃ P : K[X],P.degree< (5:WithBot ℕ) ∧
      ∀ i : Fin 18,i≠0 → b i=0 →
        Lm i=P.eval (reflectedClock A i)*quadraticSeed A b i := by
  let a := minimumInternalMaskWeights b
  let y := reflectedClock A
  let h := quadraticSeed A b
  let G := ghostSpace a
  let B := weightedBand y (minimumInternalH A b) 5
  let Xr := G⊓annih B
  let M := diag (ghostIndicator a)
  have band : B≤ G := by
    change weightedBand y (ghostRestrictRow a h) 5≤ ghostSpace a
    rw [←masked_weightedBand_eq a y h 5]
    rintro _ ⟨v,_,rfl⟩
    exact ghost_axis_mask_image_is_raw a v
  have rawKernel : (zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→ K))=Xr :=
    actual_minimum_delayed_raw_quintic_five_mark_kernel strict ho f6 D F
  have masked : M Lm∈G⊓annih Xr := by
    refine Submodule.mem_inf.mpr ⟨ghost_axis_mask_image_is_raw a Lm,mem_annih.mpr ?_⟩
    intro v vX
    have vFV : v∈(zeroSpace A 5⊓ghostSpace b : Submodule K (Fin 18→ K)) :=
      rawKernel.symm ▸ vX
    have zero := mem_annih.mp input v (zeroSpace_le_treeSpace A 5 (Submodule.mem_inf.mp vFV).1)
    change row (diag (ghostIndicator a) Lm) v=0
    rw [row_diag,ghost_axis_mask_fixes_raw (Submodule.mem_inf.mp vX).1]
    exact zero
  rw [show G⊓annih Xr=B from ghost_restricted_double_annihilator band] at masked
  obtain ⟨P,p,e⟩ := mem_weightedBand.mp masked
  refine ⟨P,p,fun i no raw=>?_⟩
  have atI : a i=0 := by simp [a,minimumInternalMaskWeights,no,raw]
  have read := congrFun e i
  change weightedEval y (ghostRestrictRow a h) P i=M Lm i at read
  have maskOne : ghostIndicator a i=1 := by simp [ghostIndicator,atI]
  have hSame : ghostRestrictRow a h i=h i := by simp [ghostRestrictRow,atI]
  change weightedEval y (ghostRestrictRow a h) P i=diag (ghostIndicator a) Lm i at read
  rw [weightedEval_apply,diag_apply,maskOne,one_mul,hSame] at read
  exact read.symm

#print axioms actual_minimum_quintic_annihilator_raw_fit

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
