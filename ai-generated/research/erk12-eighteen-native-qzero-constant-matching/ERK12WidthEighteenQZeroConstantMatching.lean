module
public import ERK12NativeCardinalDegree
public import ERK12WidthEighteenPrefixPrimitiveShadow
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem scalar_terminal_no_other_read {i j : Fin 18} (ne : i≠j) :
    coordinate (K:=K) j i=0 := by
  classical
  simp [coordinate,ne]

theorem sharp_normalizedTerminal_early_zero {cut i : Fin 18} (early : i < cut) :
    sharpNormalizedTerminal b i=0 := by
  have it : i≠Fin.last 17 := fun e=>not_lt_of_ge (Fin.le_last cut) (e ▸ early)
  simp only [sharpNormalizedTerminal,Pi.smul_apply,smul_eq_mul,scalar_terminal_no_other_read it,mul_zero]

/-- The original Q=0 relation clears the literal whole early
constant fibre on every nonzero nonmodel original clock. -/
theorem actual_qzero_nonmodel_constant_matches
    {cut : Fin 18} {g η : Fin 18 → K} {α a : K}
    (core : g∈sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (a0 : a≠0) (aD : originalLobattoClockD a≠0) :
    blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a cut.val := by
  let k := a*originalLobattoClockD a
  have kn : k≠0 := mul_ne_zero a0 aD
  refine ⟨k⁻¹•g,(sharpRawAnchoredBalanced A b).smul_mem _ core,fun i early atA=>?_⟩
  have model : unitSixModel A i=k := by
    rw [unitSixModel_at]
    simp only [atA,k,originalLobattoClockD]
  have e := congrFun Qzero i
  have t := sharp_normalizedTerminal_early_zero (b:=b) (show i < cut from early)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,t,late i early,mul_zero,zero_add,add_zero,model] at e
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,←e,inv_mul_cancel₀ kn]

/-- If one true model constant had no measured original detector,
its anchored scalar cardinal can be cleared on the entire measured
prefix by a genuine original core column. -/
theorem actual_qzero_missing_model_cardinal_clear
    {cut : Fin 18} {g η : Fin 18 → K} {α γ : K}
    (core : g∈sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (root : originalLobattoClockD γ=0)
    (missing : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ cut.val) :
    ∃ u∈sharpRawAnchoredBalanced A b,∀ i : Fin 18,i < cut →
      u i=(cardinalInput γ).eval (nodes A i) := by
  have mask : MaskInvariant (nodes A) (sharpRawAnchoredBalanced A b) :=
    clock_mask_invariant (fun _ hv=>sharp_raw_anchored_balanced_clock_invariant (Submodule.mem_map_of_mem hv))
  have bad (a : K)
      (paid : a∈failedNodes (nodes A) 1 (sharpRawAnchoredBalanced A b) cut.val) :
      (cardinalInput γ).eval a=0 := by
    obtain ⟨a0,no⟩ := mem_failedNodes.mp paid
    have distinct : a≠γ := by
      intro same
      apply no
      rwa [same]
    have aD : originalLobattoClockD a=0 := by
      by_contra n
      exact no (actual_qzero_nonmodel_constant_matches core late Qzero a0 n)
    exact cardinal_input_other_zero γ a distinct root aD
  obtain ⟨u,old,rep⟩ := exists_masked_prefix_lift (nodes A) 1 mask cut.val (cardinalInput γ)
    (cardinal_input_anchored γ) bad
  exact ⟨u,old,fun i hi=>by simpa only [Pi.one_apply,mul_one] using rep i hi⟩

/-- Paid whole-prefix primitive of that exact missing-node cardinal.
No claims about chronology of the first true openings are used. -/
theorem actual_qzero_missing_model_paid_shadow
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α γ : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (root : originalLobattoClockD γ=0)
    (missing : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ cut.val) :
    ∃ v∈sharpRawAnchoredBalanced A b,∃ P : K[X],P.degree<((r+1:ℕ):WithBot ℕ) ∧
      ∀ i : Fin 18,i < cut →
        (primitive (cardinalInput γ)).eval (nodes A i)=v i+P.eval (nodes A i)*w i := by
  obtain ⟨u,inG,read⟩ := actual_qzero_missing_model_cardinal_clear core late Qzero root missing
  exact actual_all_raw_prefix_primitive_shadow strict ho f6 allRaw late line head
    (cardinalInput γ) (cardinal_input_degree γ) inG read

#print axioms actual_qzero_nonmodel_constant_matches
#print axioms actual_qzero_missing_model_cardinal_clear
#print axioms actual_qzero_missing_model_paid_shadow

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
