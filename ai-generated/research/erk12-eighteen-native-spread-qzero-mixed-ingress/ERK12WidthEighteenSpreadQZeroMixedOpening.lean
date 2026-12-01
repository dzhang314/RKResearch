module
public import ERK12WidthEighteenSpreadPaidPrimitive
public import ERK12WidthEighteenSpreadPrefixTwoReads
public import ERK12WidthEighteenQZeroMixedOpening
public import ERK12WidthEighteenQZeroOneStep
public import ERK12WidthEighteenPrefixTwoReads
public import ERKNativeTwoReadCapacity
public import ERKNativeBlockMatchClockStep

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- If an actual model constant first becomes visible at the next
original row, the actual raw head also first becomes visible
at that row. The simultaneous feature tie has nonzero slope. -/
theorem actual_spread_qzero_first_model_constant_is_mixed
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut i : Fin 18} (early : i < cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α a : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (root : originalLobattoClockD a=0)
    (prior : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a i.val)
    (new : ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a (i.val+1)) :
    nodes A i=a ∧
      blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a i.val ∧
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a (i.val+1) ∧
      ∃ z : K,z≠0 ∧ blockMatch (nodes A) (1-z • w) (sharpRawAnchoredBalanced A b) a (i.val+1) := by
  let G := sharpRawAnchoredBalanced A b
  let J := primitive (cardinalInput a)
  let n : Fin 18 := ⟨i.val+1,(Nat.succ_le_of_lt early).trans_lt cut.isLt⟩
  have nn : n ≤ cut := Nat.succ_le_of_lt early
  have before : i ≤ n := Nat.le_succ _
  have label : nodes A i=a := clock_of_first_failed_actual_read i prior (afterFail:=new)
  let x : ClockSite (nodes A) := clockLabel (nodes A) i
  have xa : (x:K)=a := label
  let L := sharpPrefixFibreRead A n x
  let L₀ := sharpPrefixFibreRead A i x
  let U := G.map L
  let U₀ := G.map L₀
  obtain ⟨v,hv,P,_,trace⟩ := actual_qzero_spread_free_cardinal_next_step strict ho f6
    (le_of_lt early) nn (show n.val ≤ i.val+1 from le_rfl) late line head core Qzero root prior
  have vU : L v∈U := Submodule.mem_map_of_mem hv
  have vU₀ : L₀ v∈U₀ := Submodule.mem_map_of_mem hv
  have Jnz : J.eval (x:K)≠0 := by rw [xa]; exact cardinal_input_primitive_nonzero a a root root
  have point : J.eval (x:K) • L 1=L v+P.eval (x:K) • L w :=
    sharp_paid_shadow_fibre_relation n x trace
  have point₀ : J.eval (x:K) • L₀ 1=L₀ v+P.eval (x:K) • L₀ w :=
    sharp_paid_shadow_fibre_relation i x (fun j h=>trace j (h.trans_le before))
  have I₀ : L₀ 1∈U₀ := (sharp_blockMatch_iff_fibre_read i x G 1).mp (by rwa [xa])
  have I : L 1∉U := by
    intro yes
    have same := (sharp_blockMatch_iff_fibre_read n x G 1).mpr yes
    rw [xa] at same
    exact new same
  have Pnz : P.eval (x:K)≠0 := by
    intro z
    apply I
    exact scalar_clear_of_paid_zero_head vU Jnz (by simpa only [z,zero_smul,add_zero] using point)
  have wOld : L₀ w∈U₀ :=
    head_clear_of_paid_relation vU₀ (U₀.smul_mem _ I₀) Pnz point₀
  have wNew : L w∉U := by
    intro yes
    exact I (scalar_clear_of_paid_zero_head (U.add_mem vU (U.smul_mem _ yes)) Jnz point)
  let z := P.eval (x:K)/J.eval (x:K)
  have zNZ : z≠0 := div_ne_zero Pnz Jnz
  have sh : L (1-z • w)∈U := by
    have pay := congrArg (fun v : ClockFiber (nodes A) x → K=>(J.eval (x:K))⁻¹ • v) point
    simp only [smul_add,smul_smul,inv_mul_cancel₀ Jnz,one_smul] at pay
    rw [map_sub,map_smul,pay]
    have cz : z=(J.eval (x:K))⁻¹*P.eval (x:K) := by
      change P.eval (x:K)/J.eval (x:K)=(J.eval (x:K))⁻¹*P.eval (x:K)
      rw [div_eq_mul_inv,mul_comm]
    rw [cz,add_sub_cancel_right]
    exact U.smul_mem _ vU
  refine ⟨label,?_,?_,z,zNZ,?_⟩
  · have one := (sharp_blockMatch_iff_fibre_read i x G w).mpr wOld
    rwa [xa] at one
  · intro m
    apply wNew
    exact (sharp_blockMatch_iff_fibre_read n x G w).mp (by rwa [xa])
  · have one := (sharp_blockMatch_iff_fibre_read n x G (1-z • w)).mpr sh
    rwa [xa] at one

/-- No second local rank can occur at a true model clock while a
still-free model cardinal is paid one more row. This covers both
the off-diagonal and the genuine diagonal primitive. -/
theorem actual_spread_qzero_free_cardinal_forbids_model_completion
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut inputStop outputStop : Fin 18} (inputLE : inputStop ≤ cut) (outputLE : outputStop ≤ cut)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α a : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (root : originalLobattoClockD a=0)
    (free : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a inputStop.val)
    (x : ClockSite (nodes A)) (xRoot : originalLobattoClockD (x:K)=0) :
    let L := sharpPrefixFibreRead A outputStop x
    finrank K ((treeSpace A 6).map L)-
      finrank K ((sharpRawAnchoredBalanced A b).map L)≤1 := by
  obtain ⟨v,hv,P,_,trace⟩ := actual_qzero_spread_free_cardinal_next_step strict ho f6
    inputLE outputLE step late line head core Qzero root free
  have span := actual_spread_prefix_local_two_read_span ho outputStop
    (late.mono outputLE) line head x
  exact two_vector_capacity_of_scalar_relation span (Submodule.mem_map_of_mem hv)
    (cardinal_input_primitive_nonzero a (x:K) root xRoot)
    (sharp_paid_shadow_fibre_relation outputStop x trace)

#print axioms actual_spread_qzero_first_model_constant_is_mixed
#print axioms actual_spread_qzero_free_cardinal_forbids_model_completion

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
