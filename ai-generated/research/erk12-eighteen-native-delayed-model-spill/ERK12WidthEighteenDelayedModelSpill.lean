module
public import ERK12WidthEighteenAllRawLateSpill
public import ERK12WidthEighteenSharpInvariantCore
public import ERK12WidthEighteenTerminalModel
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape Module Polynomial
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

/-- Split off the actual invariant core once, without changing
any element of the clock chain. -/
theorem chain_eq_core_sup_moving {V : Type*} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (U : Submodule K V) (w : V) (n : ℕ) :
    chain T U w n=U ⊔ chain T ⊥ w n := by
  induction n with
  | zero => simp [chain]
  | succ n ih => simp only [chain,ih,sup_assoc]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

abbrev sharpNormalizedTerminal (b : Fin 18 → K) : Fin 18 → K :=
  ((42:K)*b (Fin.last 17))⁻¹ • coordinate (K:=K) (Fin.last 17)

/-- Original delayed terminal model against the actual invariant
core, clock head, and one physical late pure line. The polynomial Q
is an earned head coefficient and is not assumed nonzero. -/
theorem actual_all_raw_delayed_terminal_head_relation
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    {η : Fin 18 → K}
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1)) :
    ∃ u ∈ sharpRawAnchoredBalanced A b,∃ (Q : K[X]) (α : K),
      Q.degree<((r+1:ℕ):WithBot ℕ) ∧
      unitSixModel A=sharpNormalizedTerminal b+u+weightedEval (nodes A) w Q+α • η := by
  let t := Fin.last 17
  have p := actual_sharp_protected_successors_native strict ho f6
  have only (i : Fin 18) (off : nodes A i≠1) : coordinate (K:=K) t i=0 := by
    have it : i≠t := fun e=>off (e ▸ p.lastUnit)
    simp [coordinate,it]
  have nz : row b (coordinate (K:=K) t)≠0 := by rw [row_coordinate]; exact p.lastLive
  have terminal := actual_unit_clock_marker_normalized strict ho p.lastAxis only nz
  rw [row_coordinate] at terminal
  change sharpNormalizedTerminal b-unitSixModel A ∈ zeroSpace A 6 at terminal
  rw [line,actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw,head,
    chain_eq_core_sup_moving,←weightedBand_eq_actual_clock_chain] at terminal
  obtain ⟨g,hg,l,hl,rep⟩ := Submodule.mem_sup.mp terminal
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hg
  obtain ⟨P,deg,rfl⟩ := mem_weightedBand.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hl
  refine ⟨-u,(sharpRawAnchoredBalanced A b).neg_mem hu,-P,-a,?_ ,?_⟩
  · rwa [degree_neg]
  · calc
      unitSixModel A =
          sharpNormalizedTerminal b-(u+weightedEval (nodes A) w P +a • η) := by
        rw [rep,sub_sub_cancel]
      _ = _ := by simp only [map_neg,neg_smul]; abel

#print axioms actual_all_raw_delayed_terminal_head_relation

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
