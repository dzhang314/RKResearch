module
public import ERK12WidthEighteenMinimumAlignedDelayed
public import ERK12WidthEighteenMinimumDelayedVisibleKernel
public import ERK12WidthEighteenMinimumLiveHead

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A terminal-visible quintic line already reads from a quartic
when both the actual core and the paid single head are present in
F4. Higher scalar head powers cannot create a new terminal read. -/
theorem actual_minimum_visible_quartic_has_terminal_read
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4) :
    ∃ u∈zeroSpace A 4,u t≠0 := by
  let L := (zeroSpace A 5).map (diag b)
  by_contra! no
  have all : L≤⊥ := by
    rintro _ ⟨v,v5,rfl⟩
    have vL : diag b v∈L := Submodule.mem_map_of_mem v5
    rw [Head.five] at v5
    obtain ⟨u,uU,Q,_,fit⟩ := HeadFiber.exists_poly v5
    have zero : v t=0 := by
      rw [fit,Pi.add_apply,weightedEval_apply,no u (inside uU),no w w4,mul_zero,add_zero]
    exact (Submodule.mem_bot K).mpr (F.weightedTerminal _ vL (by rw [diag_apply,zero,mul_zero]))
  have eq := bot_unique all
  have rank : finrank K L=1 := F.weightedRank
  rw [eq,finrank_bot] at rank
  omega

/-- A single actually paid nonzero terminal quartic reads the
whole one-dimensional weighted quintic line. -/
theorem actual_minimum_visible_quartic_weighted_eq_five
    {t : Fin 18} (last : LastActive b t) (F : MinimumDelayedVisibleGrowth A b t)
    {u : Fin 18→K} (u4 : u∈zeroSpace A 4) (ut : u t≠0) :
    (zeroSpace A 4).map (diag b)=(zeroSpace A 5).map (diag b) := by
  let J := (zeroSpace A 4).map (diag b)
  let L := (zeroSpace A 5).map (diag b)
  let g := diag b u
  have gJ : g∈J := Submodule.mem_map_of_mem u4
  have inc : J≤L := Submodule.map_mono (zeroSpace_mono A (by decide))
  have nz : g≠0 := by
    intro z
    have e := congrFun z t
    change b t*u t=0 at e
    exact (mul_ne_zero last.live ut) e
  have rL : finrank K L=1 := F.weightedRank
  have small : K∙g≤J := (Submodule.span_singleton_le_iff_mem _ _).mpr gJ
  have dJ := Submodule.finrank_mono small
  rw [finrank_span_singleton nz] at dJ
  change J=L
  apply Submodule.eq_of_le_of_finrank_le inc
  rw [rL]
  exact dJ

#print axioms actual_minimum_visible_quartic_has_terminal_read
#print axioms actual_minimum_visible_quartic_weighted_eq_five

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
