module
public import ERK12WidthEighteenQZeroRankFourPaidExits
public import ERK12WidthEighteenSpreadQZeroRankFourPaidMarkStep
public import ERK12NativeAnchoredScalarSurjection
public import ERK12NativeFixedModelCompletionExit
public import ERK12NativeMissingDerivativeFamilyExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

section
variable (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
variable {cut inputStop outputStop : Fin 18} (ie : inputStop ≤ cut) (oe : outputStop ≤ cut)
variable (step : outputStop.val ≤ inputStop.val+1)
variable {η : Fin 18→K} (late : LateAt cut.val η)
variable (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
variable {w : Fin 18→K}
variable (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 4)
variable (head : sharpForwardClockSpread A=
  chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (4+1))
variable {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
variable (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
variable {M : Finset K} (five : M.card=5) (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
variable (x0 : ∀ x ∈ M,x ≠ 0) {z : K→K} (supp : ∀ x ∈ M,z x ≠ 0)
include strict ho f6 ie oe step late line pure head core Qzero five model x0 supp

/-- Literal completion following one or two already observed
nonmodel marks is impossible. It pays full-support P2 or P1,
respectively, at its genuine fixed model clock. -/
theorem actual_spread_qzero_rank_four_marked_completion_false
    {B : Finset K} (few : 1 ≤ B.card ∧ B.card ≤ 2)
    (off : ∀ x ∈ M,x ∉ B) {a : K} (aM : a ∈ M)
    (old : SharpClockMarkState A b w inputStop M B z)
    (new : SharpClockMarkState A b w outputStop M (insert a B) z) :
    False := by
  let s := 3-B.card
  have sroom : 1 ≤ s ∧ s ≤ 2 := by dsimp [s]; omega
  have degree : B.card+s=3 := by dsimp [s]; omega
  let Z := fun x : K=>(finiteClockFactors B).eval x/(z x)
  have nz (x : K) (xm : x ∈ M) : Z x ≠ 0 :=
    div_ne_zero (finite_clock_factors_eval_nonzero B (off x xm)) (supp x xm)
  have forward := actual_spread_rank_four_qzero_paid_mark_step strict ho f6 ie oe step late
    line pure head core Qzero five model x0 supp (off a aM) degree old new
  obtain ⟨F⟩ := anchored_grid_forward_gives_derivative_family M five x0 Z a s M
    (fun _ hx=>hx) (by omega) nz forward
  exact fixed_full_support_small_completion_false five (fun x hx=>(model x).mp hx) aM sroom nz F

/-- With no mark before the first completion gamma, the very
next literal changed clock pays a missing-model P2 family. -/
theorem actual_spread_qzero_rank_four_next_after_bare_first_false
    {γ a : K} (γM : γ ∈ M) (fresh : a ∉ ({γ}:Finset K))
    (old : SharpClockMarkState A b w inputStop M ({γ}:Finset K) z)
    (new : SharpClockMarkState A b w outputStop M (insert a ({γ}:Finset K)) z) :
    False := by
  let B : Finset K := {γ}
  let Z := fun x : K=>(finiteClockFactors B).eval x/(z x)
  have goalRoom : 2<(M.erase γ).card := by rw [Finset.card_erase_of_mem γM,five] <;> decide
  have off (x : K) (hx : x ≠ γ) : x ∉ B := by
    intro h
    exact hx (Finset.mem_singleton.mp h)
  have nz (x : K) (xm : x ∈ M) (hx : x ≠ γ) : Z x ≠ 0 :=
    div_ne_zero (finite_clock_factors_eval_nonzero B (off x hx)) (supp x xm)
  have Z0 : Z γ=0 := by
    dsimp only [Z]
    rw [finite_clock_factors_eval_zero B (Finset.mem_singleton.mpr rfl),zero_div]
  have deg : B.card+2=3 := by simp [B]
  have forward := actual_spread_rank_four_qzero_paid_mark_step strict ho f6 ie oe step late
    line pure head core Qzero five model x0 supp fresh deg old new
  obtain ⟨F⟩ := anchored_grid_forward_gives_derivative_family M five x0 Z a 2 (M.erase γ)
    (fun _ hx=>Finset.mem_of_mem_erase hx) goalRoom
    (fun x hx=>nz x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)) forward
  exact one_missing_model_anchored_derivative_family_false five x0 γM Z0 nz F
end

#print axioms actual_spread_qzero_rank_four_marked_completion_false
#print axioms actual_spread_qzero_rank_four_next_after_bare_first_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
