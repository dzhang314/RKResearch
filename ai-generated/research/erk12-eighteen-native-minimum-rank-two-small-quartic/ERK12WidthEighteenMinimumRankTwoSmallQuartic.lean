module
public import ERK12WidthEighteenMinimumRankTwoQuarticGeometry
public import ERK12WidthEighteenMinimumCoreScoreSilence
public import RKCert.ReviewedNative.ERKGradeEightOffCore
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix

noncomputable section

section Generic

variable {K : Type*} [Field K] {s : ℕ}

/-- If products of the generating subspace's actual reads stay
inside the clock-stable target, so do mixed products of two
original one-clock-shift lifts. -/
theorem clock_shift_sup_mul_closed {U V : Submodule K (Fin s→K)} {c : Fin s→K}
    (gen : V⊔V.map (diag c)=U) (stable : U.map (diag c)≤U)
    (paid : ∀ x∈V,∀ y∈V,x*y∈U) :
    ∀ x∈U,∀ y∈U,x*y∈U := by
  intro x hx y hy
  rw [←gen] at hx hy
  obtain ⟨a,aV,_,⟨b,bV,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨d,dV,_,⟨e,eV,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
  have bind : (a+diag c b)*(d+diag c e)=
      a*d+diag c (a*e+b*d)+diag c (diag c (b*e)) := by
    funext i
    simp only [Pi.mul_apply,Pi.add_apply,diag_apply]
    ring
  have next (v : Fin s→K) (vU : v∈U) : diag c v∈U := stable (Submodule.mem_map_of_mem vU)
  rw [bind]
  exact U.add_mem (U.add_mem (paid a aV d dV) (next _ (U.add_mem (paid a aV e eV)
    (paid b bV d dV)))) (next _ (next _ (paid b bV e eV)))

end Generic

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Exclude the genuine F4=3 branch on seven actual off-unit
scores, using the published native off-core derivative argument.
No raw or living coordinate is removed. -/
theorem actual_minimum_rank_two_small_quartic_false
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A 2 U w) (core : zeroSpace A 3≤U) (f4 : WidthPureRank A 4=3)
    (S : Finset (Fin 18)) (seven : S.card=7) (inj : Set.InjOn (reflectedClock A) S)
    (scores : ∀ i∈S,b i≠0 ∨ i=0) (offUnit : ∀ i∈S,nodes A i≠1)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a) : False := by
  obtain ⟨dU,d3,caseSplit⟩ := actual_minimum_rank_two_quartic_geometry strict ho f6 Head core
  obtain ⟨equal,gen⟩ : zeroSpace A 4=U ∧
      zeroSpace A 3⊔(zeroSpace A 3).map (diag (nodes A))=U := by
    rcases caseSplit with small|large
    · exact small
    · have impossible := f4.symm.trans large.1
      omega
  have quiet := actual_minimum_seven_scores_core_silent strict ho f6 D F S seven inj scores offUnit
    T four active equal.ge Head.stable
  have paid (x : Fin 18→K) (hx : x∈zeroSpace A 3) (y : Fin 18→K) (hy : y∈zeroSpace A 3) :
      x*y∈U := by
    have prod := zeroSpace_mul hx hy
    refine actual_minimum_silent_sextic_in_core strict ho F Head prod (fun i=>?_ )
    rw [Pi.mul_apply,←mul_assoc,quiet x (core hx) i,zero_mul]
  have closed := clock_shift_sup_mul_closed gen Head.stable paid
  exact no_rank_three_clock_core_at_order_ten strict ho (by decide) U Head.stable equal dU d3 closed

#print axioms clock_shift_sup_mul_closed
#print axioms actual_minimum_rank_two_small_quartic_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
