module
public import SDIRKSevenVisibleGhostExactSound
public import SDIRKSevenVisibleMixed
public import SDIRKSevenExactCrossContacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.Graded
open RKResearch.Certified.MixedResidue
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

noncomputable section
variable {K : Type} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- With zero weighted quadratic response and a nonzero first-neighbor
seed, both paid cubic generators vanish on every live weight. This
stage-space argument itself uses no modular or exact scalar receipts. -/
theorem actual_cubic_hidden_of_seed_invisible_kappa_ne
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (w0 : weightedSeed A b=0) (hk : arithmeticKappa (frontFirstGap γ A)≠0) :
    zeroSpace A 3≤ghostSpace b := by
  let g := SDIRKSix.seed A
  let Ng := SDIRKSix.tapMap A γ g
  have s1 : g 1≠0 := by
    intro e
    have r := (actual_front_local_reads ho ha hd hγ).seed1
    change seed γ⁻¹ A 1=arithmeticKappa (frontFirstGap γ A) at r
    rw [seed_scale] at r
    change (γ⁻¹)^2*g 1=arithmeticKappa (frontFirstGap γ A) at r
    rw [e,mul_zero] at r
    exact hk r.symm
  intro v hv
  let a := v 0/γ^2
  let t := (v 1-a*g 1)/(A 1 0*γ^2)
  have hg : g∈zeroSpace A 3 := zeroSpace_mono A (by decide : 2≤3) (SDIRKSix.seed_zero A)
  have hNg : Ng∈zeroSpace A 3 := SDIRKSeven.tap_seed_zero ho
  have ht := SDIRKSeven.first_tap_ne_zero ho ha hd hγ
  have rep : v=a • g+t • Ng := by
    apply sub_eq_zero.mp
    apply SDIRKSeven.cubic_head_unique ho ha hd hγ
    · exact (zeroSpace A 3).sub_mem hv ((zeroSpace A 3).add_mem
        ((zeroSpace A 3).smul_mem _ hg) ((zeroSpace A 3).smul_mem _ hNg))
    · have n0 : Ng 0=0 := SDIRKSeven.tap₀ ha hd g
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,g,SDIRKSeven.seed₀ ha hd,n0,mul_zero,add_zero]
      dsimp [a]
      field_simp
      ring
    · have n1 : Ng 1=A 1 0*γ^2 := by
        change SDIRKSix.tapMap A γ g 1=A 1 0*γ^2
        rw [SDIRKSeven.tap₁ ha hd,show g 0=γ^2 from SDIRKSeven.seed₀ ha hd]
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,n1,g]
      dsimp [t,a]
      field_simp
      ring
  apply mem_ghostSpace.mpr
  intro i bi
  have x : g i=0 := (mul_eq_zero.mp (congrFun w0 i)).resolve_left bi
  have e := congrFun (SDIRKSeven.cubic_seed_clock ho ha hd hγ) i
  change γ^2*(nodes A i*g i-γ*g i)=g 1*Ng i at e
  rw [x,mul_zero,mul_zero,sub_self,mul_zero] at e
  have y := (mul_eq_zero.mp e.symm).resolve_left s1
  rw [rep]
  change a*g i+t*Ng i=0
  rw [x,y,mul_zero,mul_zero,add_zero]

variable [CharZero K]

/-- A zero-weight width-eight candidate cannot have a visible quadratic
seed. Both ghost-tail weights used in the rear quotient are paid before
its nonzero phase is inferred. The finite assumptions are explicit. -/
theorem actual_weighted_seed_zero_of_ghost_of_replays
    (e : VisibleGhostExactReplays) (d : allPassed=true) (r : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (ghost : 0<(ghostSet b).card) : weightedSeed A b=0 := by
  by_contra v
  have tail := actual_visible_ghost_tail ho ha hd hγ v ghost
  have b6 := (terminal_chronology ho ha hd hγ).2.1
  have fnz (n : A 2 1≠0) : frontNearTap γ A≠0 := div_ne_zero n hγ
  have rnz (n : A 6 5≠0) : rearNearTap γ A b≠0 :=
    div_ne_zero (mul_ne_zero n b6) (mul_ne_zero hγ tail.b5)
  by_cases hF : A 2 1=0 <;> by_cases hR : A 6 5=0
  · exact no_actual_ZZ ho ha hd hγ hF hR
  · exact no_actual_ZA_mixed_of_literal_replays d r ho ha hd hγ v hF (rnz hR)
  · exact no_actual_AZ_mixed_of_literal_replays d r ho ha hd hγ v (fnz hF) hR
  · exact no_visible_ghost_AA_contact_of_replays e
      (actual_visible_ghost_AA_contact ho ha hd hγ v ghost (fnz hF) (rnz hR))

theorem actual_first_weight_zero_of_ghost_of_replays
    (e : VisibleGhostExactReplays) (d : allPassed=true) (r : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (ghost : 0<(ghostSet b).card) : b 0=0 := by
  by_contra b0
  exact actual_visible_of_first_weight ha hd hγ b0
    (actual_weighted_seed_zero_of_ghost_of_replays e d r ho ha hd hγ ghost)

theorem actual_ghost_hidden_or_front_kappa_zero_of_replays
    (e : VisibleGhostExactReplays) (d : allPassed=true) (r : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (ghost : 0<(ghostSet b).card) :
    zeroSpace A 3≤ghostSpace b ∨ arithmeticKappa (frontFirstGap γ A)=0 := by
  by_cases k : arithmeticKappa (frontFirstGap γ A)=0
  · exact Or.inr k
  · exact Or.inl (actual_cubic_hidden_of_seed_invisible_kappa_ne ho ha hd hγ
      (actual_weighted_seed_zero_of_ghost_of_replays e d r ho ha hd hγ ghost) k)

#print axioms actual_cubic_hidden_of_seed_invisible_kappa_ne
#print axioms actual_weighted_seed_zero_of_ghost_of_replays
#print axioms actual_first_weight_zero_of_ghost_of_replays
#print axioms actual_ghost_hidden_or_front_kappa_zero_of_replays
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
