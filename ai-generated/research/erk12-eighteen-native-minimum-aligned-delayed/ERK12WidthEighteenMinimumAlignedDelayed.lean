module
public import ERK12WidthEighteenMarkedReverseCapacity
public import ERK12WidthEighteenMinimumLaggedFourEscape

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Exact reverse chart when the first residual vanishes and the
genuine last-active axis is not in grade-six numerical E6. Unlike
the auxiliary full-F6 stability chart this does not assume any
clock stability of F6, the raw kernel, or the weighted pure image. -/
structure MinimumAlignedDelayed (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (t : Fin 18) : Prop where
  terminalUnit : nodes A t=1
  hTerminalZero : quadraticSeed A b t=0
  measured : MeasuredMarkedReverseCapacity A b 6 4 t
  hBand : ∀ n≤4,back A b n=weightedBand (reflectedClock A) (quadraticSeed A b) n
  fourEscape : ¬ (primitiveBack A b 4).map (diag (reflectedClock A))≤primitiveBack A b 4
  hSites : 5≤(weightedSites (reflectedClock A) (quadraticSeed A b)).card

/-- Actual aligned delayed-terminal ingress with no full-pure
invariance premise and no assumed numerical grade-seven rank. -/
theorem actual_minimum_aligned_delayed
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (first : firstSeed A b=0)
    (outside : coordinate (K:=K) t∉treeSpace A 6) :
    MinimumAlignedDelayed A b t := by
  have e6 : WidthTreeRank A 6=13 := by
    rw [(actual_width_eighteen_frame strict ho).numerical6,f6]
  have cap : 18≤finrank K (treeSpace A 6)+4+1 := by
    change 18≤WidthTreeRank A 6+4+1
    omega
  have F := actual_reverse_capacity_marked_measured strict ho (j:=6) (n:=4)
    (by decide) last first outside cap
  have band := (actual_paid_reverse_unit_ranks_form_h_band strict ho (by decide) first F.flagExact).1
  have a := F.flagExact 3 (by decide)
  have d := F.flagExact 4 (by decide)
  have escape := actual_primitive_four_unit_step_not_clock_invariant strict ho (by decide)
    (by rw [←d.2,←a.2,d.1,a.1])
  have many : 5≤(weightedSites (reflectedClock A) (quadraticSeed A b)).card := by
    by_contra! few
    have whole := weightedBand_eq_range (reflectedClock A) (quadraticSeed A b) 4 (by omega)
    apply escape
    rw [←d.2,band 4 (by decide),whole]
    rintro _ ⟨v,hv,rfl⟩
    exact weighted_range_clock (reflectedClock A) (quadraticSeed A b) hv
  exact ⟨last.node_eq_one strict first,
    mem_tailZero.mp (last.seed_tail strict first 1) t le_rfl,F,band,escape,many⟩

#print axioms actual_minimum_aligned_delayed

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
