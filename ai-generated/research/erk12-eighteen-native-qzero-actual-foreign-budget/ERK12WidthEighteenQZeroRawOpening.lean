module
public import ERK12WidthEighteenQZeroOneStep
public import ERKNativeBlockMatchClockStep

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix
noncomputable section

theorem actual_chain_head_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (U : Submodule K V) (w : V) (r : ℕ) :
    w∈chain T U w (r+1) := by
  induction r with
  | zero =>
    change w∈U ⊔ K ∙ ((T^0) w)
    rw [pow_zero,Module.End.one_eq_id,LinearMap.id_apply]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  | succ r ih =>
    change w∈chain T U w (r+1) ⊔ K ∙ ((T^(r+1)) w)
    exact Submodule.mem_sup_left ih

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At each authentic first model constant detector the new literal
row itself is raw, not merely some peer at its clock. The paid
diagonal primitive is nonzero, whereas both visible read features
would vanish there if that new row were living. -/
theorem actual_qzero_first_model_constant_row_is_raw
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut i : Fin 18} (early : i < cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α a : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (root : originalLobattoClockD a=0)
    (prior : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a i.val)
    (fail : ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a (i.val+1)) :
    nodes A i=a ∧ b i=0 := by
  have ω := actual_chain_head_mem (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r
  rw [←head,←actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw] at ω
  have hm : w∈ghostSpace b := (Submodule.mem_inf.mp ω).2
  have atA := clock_of_first_failed_actual_read i prior fail
  let n : Fin 18 := ⟨i.val+1,(Nat.succ_le_of_lt early).trans_lt cut.isLt⟩
  have nn : n ≤ cut := Nat.succ_le_of_lt early
  obtain ⟨v,hv,P,_,trace⟩ := actual_qzero_free_cardinal_next_step strict ho f6 allRaw
    (le_of_lt early) nn (show n.val ≤ i.val+1 from le_rfl) late line head core Qzero root prior
  refine ⟨atA,?_⟩
  by_contra live
  have vr : v∈ghostSpace b := (mem_sharpRawAnchoredBalanced.mp hv).1.1
  have vz : v i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp vr i)).resolve_left live
  have wz : w i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp hm i)).resolve_left live
  have e := trace i (show i < n from Nat.lt_succ_self _)
  rw [atA,vz,wz,mul_zero,zero_add] at e
  exact cardinal_input_primitive_nonzero a a root root e

/-- Every witnessed model constant therefore supplies a distinct
label at a genuine early raw physical row. No assertion about
nonmodel head marks is added by this theorem. -/
theorem actual_qzero_each_observed_model_has_early_raw
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α a : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (root : originalLobattoClockD a=0)
    (seen : ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a cut.val) :
    ∃ i : Fin 18,i < cut ∧ b i=0 ∧ nodes A i=a := by
  obtain ⟨k,earlier,old,first⟩ := exists_first_failed_actual_read seen
  let i : Fin 18 := ⟨k,earlier.trans cut.isLt⟩
  have ic : i < cut := earlier
  have h := actual_qzero_first_model_constant_row_is_raw strict ho f6 allRaw ic
    late line head core Qzero root old first
  exact ⟨i,ic,h.2,h.1⟩

#print axioms actual_qzero_first_model_constant_row_is_raw
#print axioms actual_qzero_each_observed_model_has_early_raw

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
