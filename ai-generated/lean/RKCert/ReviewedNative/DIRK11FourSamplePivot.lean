module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Exact semantics of the fixed real four-sample inverse used by
the scalar contact. Every division is conditioned on a live pivot. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open scoped Matrix

structure Aug where
  lhs : Matrix (Fin 4) (Fin 4) ℝ
  rhs : Fin 4 → ℝ

def Aug.solves (A : Aug) (x : Fin 4→ℝ) : Prop := ∀ i, ∑ j, A.lhs i j*x j=A.rhs i

def Aug.swap02 (A : Aug) : Aug :=
  ⟨fun i => A.lhs ((Equiv.swap (0:Fin 4) 2) i),fun i => A.rhs ((Equiv.swap (0:Fin 4) 2) i)⟩

noncomputable def Aug.step (A : Aug) (i : Fin 4) : Aug :=
  ⟨fun k j => if k=i then A.lhs i j/A.lhs i i
      else A.lhs k j-A.lhs k i*(A.lhs i j/A.lhs i i),
    fun k => if k=i then A.rhs i/A.lhs i i
      else A.rhs k-A.lhs k i*(A.rhs i/A.lhs i i)⟩

/-- The explicit implementation overwrites the pivot column by the
literal unit column. This is equal to the arithmetic update when
the pivot is nonzero. -/
noncomputable def Aug.stepReset (A : Aug) (i : Fin 4) : Aug :=
  ⟨fun k j => if j=i then (if k=i then 1 else 0) else (A.step i).lhs k j,(A.step i).rhs⟩

theorem reset_eq (A : Aug) (i : Fin 4) (hi : A.lhs i i≠0) :
    A.stepReset i=A.step i := by
  unfold Aug.stepReset
  congr 1
  ext k j
  by_cases h : j=i
  · subst j
    by_cases hk : k=i
    · simp [hk,hi]
    · simp [hk,hi]
  · simp [h,Aug.step]

theorem unswap (A : Aug) (x : Fin 4→ℝ) (h : A.swap02.solves x) : A.solves x := by
  let e := Equiv.swap (0:Fin 4) 2
  intro i
  have f := h (e i)
  have ee : e (e i)=i := by
    simpa only [e,Equiv.symm_swap] using e.symm_apply_apply i
  change (∑ j, A.lhs (e (e i)) j*x j)=A.rhs (e (e i)) at f
  rwa [ee] at f

/-- Undo one exact Gauss--Jordan pivot. The proof reads the chosen
solution on the normalised pivot row and then on every other row. -/
theorem step_before (A : Aug) (i : Fin 4) (x : Fin 4→ℝ)
    (hi : A.lhs i i≠0) (h : (A.step i).solves x) : A.solves x := by
  have e : ∑ j, (A.lhs i j/A.lhs i i)*x j=A.rhs i/A.lhs i i := by
    simpa [Aug.step] using h i
  intro k
  by_cases hk : k=i
  · subst k
    simp only [div_eq_mul_inv] at e
    have sum : ∑ j, A.lhs i j*(A.lhs i i)⁻¹*x j =
        (∑ j, A.lhs i j*x j)*(A.lhs i i)⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [sum] at e
    exact (mul_right_cancel₀ (inv_ne_zero hi) : _ ) e
  · have ee : ∑ j, (A.lhs k j-A.lhs k i*(A.lhs i j/A.lhs i i))*x j =
      A.rhs k-A.lhs k i*(A.rhs i/A.lhs i i) := by
      simpa [Aug.step,hk] using h k
    simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,e] at ee
    linarith only [ee]

theorem stepReset_before (A : Aug) (i : Fin 4) (x : Fin 4→ℝ)
    (hi : A.lhs i i≠0) (h : (A.stepReset i).solves x) : A.solves x := by
  rw [reset_eq A i hi] at h
  exact step_before A i x hi h

noncomputable def Aug.output (A : Aug) : Aug :=
  ((((A.swap02.stepReset 0).stepReset 1).stepReset 2).stepReset 3)

private def unitColumn (A : Aug) (j : Fin 4) : Prop :=
  ∀ i, A.lhs i j=if i=j then 1 else 0

private theorem new_column (A : Aug) (j : Fin 4) : unitColumn (A.stepReset j) j := by
  intro i
  simp [Aug.stepReset]

private theorem old_column (A : Aug) (j i : Fin 4) (ne : j≠i)
    (h : unitColumn A j) : unitColumn (A.stepReset i) j := by
  intro k
  have a0 : A.lhs i j=0 := by simpa [ne.symm] using h i
  by_cases ki : k=i
  · subst k
    simp [Aug.stepReset,Aug.step,ne,ne.symm,a0]
  · simpa [Aug.stepReset,Aug.step,ne,ki,a0] using h k

theorem output_identity (A : Aug) : A.output.lhs=1 := by
  ext i j
  rw [Matrix.one_apply]
  fin_cases j
  · exact old_column _ _ _ (by decide)
      (old_column _ _ _ (by decide) (old_column _ _ _ (by decide) (new_column A.swap02 0))) i
  · exact old_column _ _ _ (by decide)
      (old_column _ _ _ (by decide) (new_column (A.swap02.stepReset 0) 1)) i
  · exact old_column _ _ _ (by decide)
      (new_column ((A.swap02.stepReset 0).stepReset 1) 2) i
  · exact new_column (((A.swap02.stepReset 0).stepReset 1).stepReset 2) 3 i

/-- Soundness of the precise pivot order used by the real contact,
including the leading swap 0<->2 and all overwritten pivot cells. -/
theorem fixed_inverse (A : Aug)
    (h0 : A.swap02.lhs 0 0≠0)
    (h1 : (A.swap02.stepReset 0).lhs 1 1≠0)
    (h2 : ((A.swap02.stepReset 0).stepReset 1).lhs 2 2≠0)
    (h3 : (((A.swap02.stepReset 0).stepReset 1).stepReset 2).lhs 3 3≠0) : A.solves A.output.rhs := by
  have endS : A.output.solves A.output.rhs := by
    intro i
    rw [output_identity]
    simp [Matrix.one_apply]
  exact unswap _ _ (stepReset_before _ _ _ h0
    (stepReset_before _ _ _ h1 (stepReset_before _ _ _ h2 (stepReset_before _ _ _ h3 endS))))

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.fixed_inverse
