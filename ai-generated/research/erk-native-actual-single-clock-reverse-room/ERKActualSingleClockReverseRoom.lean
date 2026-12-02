module

public import ERKActualLowReverseBands
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The actual reverse companion's one affine coefficient -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Localizing the quadratic seed to one actual reflected clock makes
the exact second room the span of h and its true transpose advance g.
The second room is not clock invariant, so the exact third room
adjoins Yg. The companion kills E8. This supplies an actual affine
coefficient in every genuine third-room evaluation, without a
physical-pivot calibration or any fourth-rank assumption. -/
theorem actual_single_clock_reverse_companion_expansion
    (ho : HasOrder 12 A b) (B : LowReverseBand A b) {a : K}
    (loc : ∀ i,reflectedClock A i≠a → quadraticSeed A b i=0)
    {v : Fin 18→K} (paid : v∈back A b 3) :
    let h := quadraticSeed A b
    let g := mat A.transpose h
    g∈annih (treeSpace A 8) ∧
      ∃ α β γ : K, ∀ i, v i=α*h i+(β+γ*reflectedClock A i)*g i := by
  let N := mat A.transpose
  let y := reflectedClock A
  let Y := diag y
  let h := quadraticSeed A b
  let g := N h
  have s0 : back A b 0=(⊥ : Submodule K (Fin 18→K)) := by
    change (K∙firstSeed A b)=⊥
    rw [B.firstZero,Submodule.span_zero_singleton]
  have s1 : back A b 1=K∙h := by
    change back A b 0⊔(back A b 0).map N⊔(back A b 0).map Y⊔(K∙h)=_
    rw [s0]
    simp
  have eigen : Y h=a•h := by
    ext i
    change y i*h i=a*h i
    by_cases atA : y i=a
    · rw [atA]
    · have quiet : h i=0 := loc i atA
      rw [quiet,mul_zero,mul_zero]
  have stable : (K∙h : Submodule K (Fin 18→K)).map Y≤K∙h := by
    rw [Submodule.map_span,Set.image_singleton,eigen]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr
      ((K∙h).smul_mem _ (Submodule.mem_span_singleton_self _))
  have s2 : back A b 2=(K∙h)⊔(K∙g) := by
    change back A b 1⊔(back A b 1).map N⊔(back A b 1).map Y⊔(K∙h)=_
    rw [s1,show (K∙h : Submodule K (Fin 18→K)).map N=K∙g from by
      rw [Submodule.map_span,Set.image_singleton]]
    exact le_antisymm (sup_le (sup_le le_rfl (stable.trans le_sup_left)) le_sup_left)
      (le_sup_left.trans le_sup_left)
  have join : back A b 2⊔(back A b 2).map Y=back A b 3 := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (adjointFlag_le_succ (pairCredit A b) 2) (adjointFlag_clock (pairCredit A b) 2))
    change finrank K (back A b 3)≤finrank K ↥(back A b 2⊔(back A b 2).map Y)
    have step : back A b 2<back A b 2⊔(back A b 2).map Y :=
      lt_of_le_of_ne le_sup_left (fun eq=>B.twoEscapes (le_sup_right.trans eq.ge))
    have gain := Submodule.finrank_lt_finrank_of_lt step
    rw [(B.exactRanks 2 (by decide)).1] at gain
    rw [(B.exactRanks 3 (by decide)).1]
    omega
  have mapG : (K∙g : Submodule K (Fin 18→K)).map Y=K∙(Y g) := by
    rw [Submodule.map_span,Set.image_singleton]
  have s3 : back A b 3=((K∙h)⊔(K∙g))⊔(K∙(Y g)) := by
    rw [←join,s2,Submodule.map_sup,mapG]
    exact le_antisymm
      (sup_le le_sup_left (sup_le (stable.trans (le_sup_left.trans le_sup_left)) le_sup_right))
      (sup_le le_sup_left (le_sup_right.trans le_sup_right))
  have g2 : g∈back A b 2 := by
    rw [s2]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  refine ⟨back_annih ho 8 2 (by decide) g2,?_⟩
  rw [s3] at paid
  obtain ⟨r,hr,q,hq,rfl⟩ := Submodule.mem_sup.mp paid
  obtain ⟨xh,xhH,xg,xgG,rfl⟩ := Submodule.mem_sup.mp hr
  obtain ⟨α,rfl⟩ := Submodule.mem_span_singleton.mp xhH
  obtain ⟨β,rfl⟩ := Submodule.mem_span_singleton.mp xgG
  obtain ⟨γ,rfl⟩ := Submodule.mem_span_singleton.mp hq
  refine ⟨α,β,γ,fun i=>?_⟩
  change α*h i+β*g i+γ*(y i*g i)=α*h i+(β+γ*y i)*g i
  ring

#print axioms actual_single_clock_reverse_companion_expansion

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
