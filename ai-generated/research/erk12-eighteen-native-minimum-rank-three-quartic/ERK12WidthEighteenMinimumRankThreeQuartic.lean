module
public import ERK12WidthEighteenMinimumLiveHead
public import RKCert.ReviewedNative.NativeClockChainPeel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.OneEscape
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If both ranks are actual and successive clock powers realize
the sextic, the next clock iterate of the quintic head is unpaid. -/
theorem actual_minimum_head_next_unpaid
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w) :
    (diag (nodes A)^r) w∉chain (diag (nodes A)) U w r := by
  intro top
  have low : zeroSpace A 6≤zeroSpace A 5 := by
    rw [Head.five,Head.six]
    change chain (diag (nodes A)) U w r⊔K∙((diag (nodes A)^r) w) ≤ chain (diag (nodes A)) U w r
    exact sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr top)
  have rank := Submodule.finrank_mono low
  change WidthPureRank A 6≤WidthPureRank A 5 at rank
  rw [f6,actual_width18_quintic_pure_rank_five strict ho] at rank
  exact (by decide : ¬6≤5) rank

private theorem minimum_chain_rank_cap
    (L : (Fin 18→K)→ₗ[K](Fin 18→K)) (U : Submodule K (Fin 18→K))
    (w : Fin 18→K) (n : ℕ) :
    finrank K (chain L U w n)≤finrank K U+n := by
  classical
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change finrank K (chain L U w n⊔K∙((L^n) w) : Submodule K (Fin 18→K))≤_
    have add := Submodule.finrank_add_le_finrank_add_finrank (chain L U w n) (K∙((L^n) w))
    have line : finrank K (K∙((L^n) w))≤1 :=
      (finrank_span_le_card ({(L^n) w}:Set (Fin 18→K))).trans (by simp)
    omega

/-- Once the original cubic pures are in a head of length three's
invariant core, the full actual quartic is the first two head
powers plus that core. Both reads w and Cw are genuinely paid
through grade four, while w is outside U. -/
theorem actual_minimum_rank_three_quartic_reads
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A 3 U w) (core : zeroSpace A 3≤U) :
    zeroSpace A 4=chain (diag (nodes A)) U w 2 ∧
      w∈zeroSpace A 4 ∧ diag (nodes A) w∈zeroSpace A 4 ∧ w∉U := by
  let L := diag (nodes A)
  have dU : finrank K U=2 := by have h:=Head.rank; omega
  have lower := erk_paid_rank_interval strict ho (a:=1) (q:=3) (by decide) (by decide) (by decide)
  change finrank K (zeroSpace A 1)+2≤WidthPureRank A 3 at lower
  have rankU : finrank K U≤WidthPureRank A 3 := by omega
  have eqU : zeroSpace A 3=U := Submodule.eq_of_le_of_finrank_le core rankU
  have sep : PolySeparated A 3 :=
    PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=3) (by decide))
  have gain := clock_invariant_outgoing strict sep eqU.ge Head.stable
  change finrank K U+2≤WidthPureRank A 4 at gain
  have unpaid : (L^3) w∉chain L U w 3 := actual_minimum_head_next_unpaid strict ho f6 Head
  have incl : zeroSpace A 4≤chain L U w 2 := by
    intro v hv
    have pure : v∈zeroSpace A 5 := zeroSpace_mono A (by decide : 4≤5) hv
    have move : L v∈zeroSpace A 5 := diag_zeroSpace A 4 hv
    rw [Head.five] at pure move
    exact clock_chain_drop_of_next_unpaid (D:=L) Head.stable 2 unpaid pure move
  have d := minimum_chain_rank_cap L U w 2
  have quartic : zeroSpace A 4=chain L U w 2 :=
    Submodule.eq_of_le_of_finrank_le incl (by change finrank K (chain L U w 2)≤WidthPureRank A 4; omega)
  have powers := (clock_chain_le_iff (T:=L) (U:=U) (w:=w) 2).mp quartic.ge
  have nz : w∉U := by
    intro wU
    have stays (j : ℕ) : (L^j) w∈U := by
      induction j with
      | zero => simpa only [pow_zero,Module.End.one_apply] using wU
      | succ j ih =>
        rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
        exact Head.stable (Submodule.mem_map_of_mem ih)
    exact unpaid (((clock_chain_le_iff (T:=L) (U:=U) (w:=w) 3).mp le_rfl).1 (stays 3))
  refine ⟨quartic,?_,?_,nz⟩
  · simpa only [pow_zero,Module.End.one_apply] using powers.2 0 (by decide)
  · simpa only [pow_one] using powers.2 1 (by decide)

#print axioms actual_minimum_head_next_unpaid
#print axioms actual_minimum_rank_three_quartic_reads

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
