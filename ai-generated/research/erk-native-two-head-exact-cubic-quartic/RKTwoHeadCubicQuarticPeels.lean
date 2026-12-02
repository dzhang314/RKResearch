module

public import RKCert.ReviewedNative.GradedDefects
public import RKCert.ReviewedNative.NativeClockChainPeel

@[expose] public section

/-! # Read the actual cubic/quartic spaces inside the minimum two-head flag -/
namespace RKResearch.Certified.Graded

open Module RKCert.OneEscape
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K}

/-- Two genuine successive clock peels separate the cubic core
from the quartic first head. This uses neither a terminal axis,
a clock ordering, nor a statement about original zero weights. -/
theorem two_head_cubic_quartic_peels
    (strictGrowth : zeroSpace A 5<zeroSpace A 6)
    {U : Submodule K (Fin s→K)} {w : Fin s→K}
    (stable : U.map (diag (nodes A))≤U)
    (five : zeroSpace A 5=chain (diag (nodes A)) U w 2)
    (six : zeroSpace A 6=chain (diag (nodes A)) U w 3) :
    zeroSpace A 3≤U ∧ zeroSpace A 4≤chain (diag (nodes A)) U w 1 := by
  let D := diag (nodes A)
  have top : (D^2) w∉chain D U w 2 := by
    intro mem
    have inc : zeroSpace A 6≤zeroSpace A 5 := by
      rw [six,five]
      change chain D U w 2⊔K∙((D^2) w)≤chain D U w 2
      exact sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
    exact (not_le_of_gt strictGrowth) inc
  have quartic : zeroSpace A 4≤chain D U w 1 := by
    intro v hv
    have old : v∈zeroSpace A 5 := zeroSpace_mono A (by decide : 4≤5) hv
    have new : D v∈zeroSpace A 5 := diag_zeroSpace A 4 hv
    rw [five] at old new
    exact clock_chain_drop_of_next_unpaid (D:=D) stable 1 top old new
  have first : (D^1) w∉chain D U w 1 := by
    intro inOne
    have advance : (chain D U w 1).map D≤chain D U w 2 :=
      le_sup_right.trans (clock_chain_next stable (by decide : 0<1)).le
    have moved := advance (Submodule.mem_map_of_mem (f:=D) inOne)
    have step : (D^2) w=D ((D^1) w) := by
      rw [show (2:ℕ)=1+1 by rfl,pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
    exact top (step.symm ▸ moved)
  refine ⟨?_,quartic⟩
  intro v hv
  exact clock_chain_drop_of_next_unpaid (D:=D) stable 0 first
    (quartic (zeroSpace_mono A (by decide : 3≤4) hv)) (quartic (diag_zeroSpace A 3 hv))

#print axioms two_head_cubic_quartic_peels

end
end RKResearch.Certified.Graded
end
