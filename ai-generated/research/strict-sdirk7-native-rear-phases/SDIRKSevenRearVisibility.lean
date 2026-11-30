module
public import SDIRKSevenRearPhases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The visible chart earns the last local weight -/

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open SDIRKSix (coord diag_coord probe_coord)
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- A nonzero actual terminal seed forces the third-from-last physical
weight to be live. This reads just the first and second adjoint defects
at original slot five; no division by a putative ghost is used. -/
theorem actual_rear_weight_live_of_seed (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (g7 : SDIRKSix.seed A 7≠0) :
    b 5≠0 := by
  intro b5
  have hn (i : Fin 8) : A i i≠0 := hd i ▸ hγ
  obtain ⟨b7,b6,_,distinct,_⟩ := terminal_chronology ho ha hd hγ
  have e := actual_adjoint_clock ho ha hn 5
  rw [adjoint_at_third_last ha hd,b5,mul_zero,zero_add,zero_mul] at e
  have v := congrFun (actual_reflected_weighted_seed ho ha hd hγ) 5
  change b 5*SDIRKSix.seed A 5=
    (SDIRKSix.seed A 7/γ^2)*reflectedD₂ A b 5 at v
  rw [b5,zero_mul] at v
  have f : reflectedD₂ A b 5=0 :=
    (mul_eq_zero.mp v.symm).resolve_left (div_ne_zero g7 (pow_ne_zero 2 hγ))
  change reflectedStageRow A b 1 5=0 at f
  rw [reflectedStageRow_one_apply,adjoint_at_third_last ha hd,
    diag_apply,diag_apply,diag_apply,b5] at f
  simp only [zero_mul,mul_zero,zero_add,sub_zero] at f
  have two : (2:K)≠0 := by
    simpa only [Nat.cast_ofNat] using (ho.natCast_isUnit (n:=2) (by decide) (by decide)).ne_zero
  have p : A 6 5*(b 6*reflectedClock A 6)+A 7 5*(b 7*reflectedClock A 7)=0 :=
    (mul_eq_zero.mp f).resolve_left two
  have diff : reflectedClock A 6-reflectedClock A 7≠0 := by
    intro t
    change (1-nodes A 6)-(1-nodes A 7)=0 at t
    apply distinct
    linear_combination t
  have annih6 : (A 6 5*b 6)*(reflectedClock A 6-reflectedClock A 7)=0 := by
    linear_combination p-(reflectedClock A 7)*e
  have a65 : A 6 5=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp annih6).resolve_right diff)).resolve_right b6
  rw [a65,zero_mul,zero_add] at e
  have a75 : A 7 5=0 := (mul_eq_zero.mp e).resolve_right b7
  let f₅ := coord (5:Fin 8) (K:=K)
  have hm : mat A f₅=γ • f₅ := by
    change mat A (coord 5)=γ • coord 5
    rw [mat_coord_third_last ha hd,a65,a75]
    simp only [zero_smul,add_zero]
  have hr : volterra A f₅=-(γ^2) • f₅ := by
    change diag (nodes A) (mat A f₅)-mat A (diag (nodes A) f₅)-mat A (mat A f₅)=_
    rw [hm]
    have hc : diag (nodes A) f₅=nodes A 5 • f₅ := diag_coord _ _
    rw [hc,map_smul,map_smul,map_smul,hc,hm]
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have quiet (k : ℕ) : probe A b k f₅=0 := by
    change probe A b k (coord 5)=0
    rw [probe_coord,b5,zero_mul]
  have q := congrFun (actual_invisible_eigen_zero ho ha hn hr quiet) 5
  simp [f₅,coord] at q

theorem actual_rear_phase_of_visible (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (visible : weightedSeed A b≠0) :
    RearZeroPhase γ A b ∨ RearArithmeticPhase γ A b := by
  have g7 := (terminal_seed_formula ho ha hd hγ).1 visible
  exact actual_rear_phase ho ha hd hγ (actual_rear_weight_live_of_seed ho ha hd hγ g7)

/-- Bind the ghost-safe rear D₂ profile to the original quadratic seed
when that seed is visible. Only the three proven-live weights are used. -/
theorem actual_rearQuad_eq_seed (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (g7 : SDIRKSix.seed A 7≠0) (i : Fin 3) :
    rearQuad γ A b i=(endScale γ⁻¹ A)⁻¹*seed γ⁻¹ A (rearStage i) := by
  let j := rearStage i
  have h5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  obtain ⟨h7,h6,_,_,_⟩ := terminal_chronology ho ha hd hγ
  have bj : b j≠0 := by
    change b (rearStage i)≠0
    fin_cases i
    exacts [h7,h6,h5]
  have e := congrFun (actual_reflected_weighted_seed ho ha hd hγ) j
  change b j*SDIRKSix.seed A j=(SDIRKSix.seed A 7/γ^2)*reflectedD₂ A b j at e
  have q : rearQuad γ A b i=SDIRKSix.seed A j/SDIRKSix.seed A 7 := by
    change reflectedD₂ A b j/(b j*γ^2)=_
    apply (div_eq_div_iff (mul_ne_zero bj (pow_ne_zero 2 hγ)) g7).mpr
    field_simp [hγ] at e
    linear_combination -e
  rw [q]
  change SDIRKSix.seed A j/SDIRKSix.seed A 7 =
    (seed γ⁻¹ A 7)⁻¹*seed γ⁻¹ A j
  rw [seed_scale]
  change SDIRKSix.seed A j/SDIRKSix.seed A 7 =
    ((γ⁻¹)^2*SDIRKSix.seed A 7)⁻¹*((γ⁻¹)^2*SDIRKSix.seed A j)
  field_simp [hγ,g7]

variable [CharZero K]

/-- Updated native doubled projection: the rear arithmetic clocks are no
longer premises, only the nonzero literal rear near-edge tap. -/
theorem actual_certificate_projection_of_rear_tap
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) {u : K}
    (hF : ∀ i : Fin 3, clock γ⁻¹ A (frontStage i)=localClock u i)
    (hTap : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0)
    (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0) :
    certificateD 0 γ⁻¹ u (rearFirstGap γ A)*certificateD 1 γ⁻¹ (rearFirstGap γ A) u+
      certificateD 1 γ⁻¹ u (rearFirstGap γ A)*certificateD 0 γ⁻¹ (rearFirstGap γ A) u=0 :=
  actual_certificate_projection_of_arithmetic ho ha hd hγ hb hF
    (actual_rear_arithmetic_clocks_of_tap ho ha hd hγ (hb 5) hTap) f1 f2 r6 r5

#print axioms actual_rear_weight_live_of_seed
#print axioms actual_rear_phase_of_visible
#print axioms actual_rearQuad_eq_seed
#print axioms actual_certificate_projection_of_rear_tap

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
