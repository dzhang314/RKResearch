module
public import ERK12WidthEighteenMarkedReverseCapacity
public import RKCert.ReviewedNative.ERKUniform

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}
variable {B : Matrix (Fin n) (Fin n) K} {w : Fin n→K}

/-- At ordinary order six, an actual last-active coordinate paid in the
cubic tree space has normalized abscissa one. No global first-adjoint
vanishing, or assumption about the last physical stage, is needed. -/
theorem order_six_last_active_cubic_axis_is_unit
    (strict : ∀ j k,j≤k → B j k=0) (ho : HasOrder 6 B w)
    {t : Fin n} (last : LastActive w t) (axis : coordinate (K:=K) t∈treeSpace B 3) :
    nodes B t=1 := by
  have a := reflectedStageRow_annih ho 3 0 (by decide)
  have h := mem_annih.mp a _ axis
  rw [row_coordinate] at h
  have w0 : reflectedStageWeight B w 0=w := by
    funext i
    simp [reflectedStageWeight]
  have m : (B.transpose *ᵥ w) t=0 := transpose_tail_zero strict last.after (i:=t) le_rfl
  rw [reflectedStageRow,w0] at h
  simp only [Nat.zero_add,Nat.cast_one,one_smul,Pi.sub_apply,reflectedStageWeight,pow_one,
    m,zero_sub,neg_eq_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left last.live)).symm

/-- Equality in the cubic midpoint width comparison forces the particular
actual last-active basis coordinate to lie in the cubic tree space.
Without this equality the argument does not infer that coordinate. -/
theorem order_six_maximum_pure_cubic_rank_forces_terminal_axis
    (strict : ∀ j k,j≤k → B j k=0) (ho : HasOrder 6 B w)
    (maximum : finrank K (zeroSpace B 3)+5=n)
    {t : Fin n} (last : LastActive w t) :
    coordinate (K:=K) t∈treeSpace B 3 := by
  have cap := erk_even_midpoint_budget strict ho (q:=3) (by decide) (by decide)
  have first : firstSeed B w=0 := by
    by_contra no
    rw [first_dim_one no] at cap
    omega
  by_contra outside
  have width := erk_midpoint_tree_rank strict ho (q:=3) (by decide) (by decide)
  have needed : n≤finrank K (treeSpace B 3)+1+1 := by omega
  have endRank := (actual_reverse_capacity_marked_measured strict ho (j:=3) (n:=1)
    (by decide) last first outside needed).stageCount
  omega

/-- When that specific basis axis is absent, the pure cubic consumes
at least one less stage room than the general order-six midpoint cap. -/
theorem order_six_off_terminal_axis_pure_cubic_width_debit
    (strict : ∀ j k,j≤k → B j k=0) (ho : HasOrder 6 B w)
    {t : Fin n} (last : LastActive w t) (outside : coordinate (K:=K) t∉treeSpace B 3) :
    finrank K (zeroSpace B 3)+6≤n := by
  have cap := erk_even_midpoint_budget strict ho (q:=3) (by decide) (by decide)
  by_contra! low
  have eq : finrank K (zeroSpace B 3)+5=n := by omega
  exact outside (order_six_maximum_pure_cubic_rank_forces_terminal_axis strict ho eq last)

#print axioms order_six_last_active_cubic_axis_is_unit
#print axioms order_six_maximum_pure_cubic_rank_forces_terminal_axis
#print axioms order_six_off_terminal_axis_pure_cubic_width_debit

end
end RKResearch.Certified.Graded
end
