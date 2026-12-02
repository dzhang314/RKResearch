module

public import RKCert.ReviewedNative.ReverseClockGain
public import RKCert.ReviewedNative.GradedProducts
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The actual three low reflected slots from width-eighteen room -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

structure LowReverseBand (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Prop where
  firstZero : firstSeed A b=0
  exactRanks : ∀ n≤3,finrank K (back A b n)=n ∧ back A b n=primitiveBack A b n
  third : back A b 3=annih (treeSpace A 7)
  twoEscapes : ¬(back A b 2).map (diag (reflectedClock A))≤back A b 2

/-- In width eighteen a true fifteen-dimensional grade-seven room
leaves just three paid reverse ranks. No four-rank saturation or
localization hypothesis is required to identify them. -/
theorem actual_low_reverse_band_of_grade_seven_room
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (aligned : firstSeed A b=0) (room : 15≤finrank K (treeSpace A 7)) :
    LowReverseBand A b := by
  have first : back A b 0=(⊥ : Submodule K (Fin 18→K)) := by
    change (K∙firstSeed A b)=⊥
    rw [aligned,Submodule.span_zero_singleton]
  have cost (n : ℕ) (hn : n≤3) : n≤finrank K (back A b n) := by
    have h := back_finrank strict ho n (by omega)
    rw [first,finrank_bot,zero_add] at h
    exact h
  have pool := finrank_annih (treeSpace A 7)
  rw [Fintype.card_fin] at pool
  have fast : primitiveBack A b 3≤annih (treeSpace A 7) :=
    primitiveBack_annih ho 7 3 (by decide)
  have cap := Submodule.finrank_mono fast
  have ranks (n : ℕ) (hn : n≤3) :
      finrank K (back A b n)=n ∧ back A b n=primitiveBack A b n := by
    have low := cost n hn
    have inc := back_le_primitiveBack (A:=A) (b:=b) n
    have compare := Submodule.finrank_mono inc
    have advance := primitiveBack_interval strict ho n (3-n) (by omega)
    rw [show n+(3-n)=3 by omega] at advance
    exact ⟨by omega,Submodule.eq_of_le_of_finrank_le inc (by omega)⟩
  have ann : back A b 3=annih (treeSpace A 7) :=
    Submodule.eq_of_le_of_finrank_le ((back_le_primitiveBack 3).trans fast)
      (by rw [(ranks 3 le_rfl).1]; omega)
  refine ⟨aligned,ranks,ann,?_⟩
  intro clock
  rw [(ranks 2 (by decide)).2] at clock
  have increase := reverse_clock_invariant_gain strict ho 2 (by decide) clock
  rw [←(ranks 2 (by decide)).2,←(ranks 3 le_rfl).2,
    (ranks 2 (by decide)).1,(ranks 3 le_rfl).1] at increase
  omega

/-- The quartic head times the actual weight row belongs to the
third low reverse slot. This is a paid rooted-tree product, not
membership inferred from a scalar-only model. -/
theorem weighted_quartic_mem_actual_low_third
    (ho : HasOrder 12 A b) (B : LowReverseBand A b) {w : Fin 18→K}
    (quartic : w∈zeroSpace A 4) : (fun i=>b i*w i)∈back A b 3 := by
  rw [B.third]
  apply mem_annih.mpr
  intro v vv
  have prod : w*v∈zeroSpace A 11 :=
    zeroSpace_mul_treeSpace ho (by decide) quartic vv
  have vanish := LinearMap.mem_ker.mp (probe_zeroSpace ho (by decide : 0+11+1≤12) prod)
  simp only [probe,row_apply,dotProduct,pow_zero,mul_one,Pi.mul_apply] at vanish ⊢
  simpa only [mul_assoc] using vanish

#print axioms actual_low_reverse_band_of_grade_seven_room
#print axioms weighted_quartic_mem_actual_low_third

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
