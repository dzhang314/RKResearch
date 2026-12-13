module

public import RKCert.ReviewedNative.Chronological.Pivots

@[expose] public section

/-! # Causal elimination without an induced quotient action

Scratch proof draft. A stage vector is cleaned by subtracting its unique
representative in U agreeing at the greedy pivot coordinates. The original
finite index type is kept; pivot coordinates are zero, not deleted.
-/
namespace RKResearch.Certified.Graded.Chronological

open Module

noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

abbrev Stages (K : Type*) (s : ℕ) := Fin s → K

def coordinateRows (U : Submodule K (Stages K s)) : Fin s → Module.Dual K U :=
  fun i => (LinearMap.proj i).comp U.subtype

@[simp] theorem coordinateRows_apply (U : Submodule K (Stages K s)) (i : Fin s) (u : U) :
    coordinateRows U i u = (u : Stages K s) i := rfl

theorem coordinateRows_separates (U : Submodule K (Stages K s)) (u : U)
    (h : ∀ i, coordinateRows U i u = 0) : u = 0 :=
  Subtype.ext (funext h)

def liftDefect (U : Submodule K (Stages K s)) : Stages K s →ₗ[K] U :=
  (evalAtPivotsEquiv (coordinateRows U) (coordinateRows_separates U)).symm.toLinearMap.comp
    (LinearMap.pi fun i => LinearMap.proj i.val)

theorem liftDefect_pivot (U : Submodule K (Stages K s)) (v : Stages K s)
    (i : pivots (K := K) (coordinateRows U)) :
    (liftDefect U v : Stages K s) i.val = v i.val := by
  let e := evalAtPivotsEquiv (coordinateRows U) (coordinateRows_separates U)
  have h := congrFun (e.apply_symm_apply (fun j => v j.val)) i
  exact h

theorem liftDefect_of_mem (U : Submodule K (Stages K s)) {v : Stages K s} (hv : v ∈ U) :
    liftDefect U v = ⟨v, hv⟩ := by
  apply (evalAtPivotsEquiv (coordinateRows U) (coordinateRows_separates U)).injective
  ext i
  simpa only [evalAtPivotsEquiv_apply, coordinateRows_apply] using liftDefect_pivot U v i

def normalize (U : Submodule K (Stages K s)) : Stages K s →ₗ[K] Stages K s :=
  LinearMap.id - U.subtype.comp (liftDefect U)

theorem normalize_apply (U : Submodule K (Stages K s)) (v : Stages K s) :
    normalize U v = v - (liftDefect U v : Stages K s) := rfl

theorem sub_normalize_mem (U : Submodule K (Stages K s)) (v : Stages K s) :
    v - normalize U v ∈ U := by
  rw [normalize_apply, sub_sub_cancel]
  exact (liftDefect U v).property

theorem normalize_ker (U : Submodule K (Stages K s)) : (normalize U).ker = U := by
  ext v
  rw [LinearMap.mem_ker, normalize_apply, sub_eq_zero]
  constructor
  · intro eq
    rw [eq]
    exact (liftDefect U v).property
  · intro hv
    rw [liftDefect_of_mem U hv]

theorem normalize_pivot (U : Submodule K (Stages K s)) (v : Stages K s)
    (i : pivots (K := K) (coordinateRows U)) :
    normalize U v i.val = 0 := by
  simp only [normalize_apply, Pi.sub_apply, liftDefect_pivot, sub_self]

theorem normalize_of_zero_pivots (U : Submodule K (Stages K s)) {v : Stages K s}
    (zero : ∀ i : pivots (K := K) (coordinateRows U), v i.val = 0) :
    normalize U v = v := by
  have hz : liftDefect U v = 0 := by
    apply (evalAtPivotsEquiv (coordinateRows U) (coordinateRows_separates U)).injective
    rw [map_zero]
    funext i
    simpa only [evalAtPivotsEquiv_apply, coordinateRows_apply, Pi.zero_apply] using
      (liftDefect_pivot U v i).trans (zero i)
  rw [normalize_apply, hz]
  exact sub_zero v

theorem normalize_anchor {s : ℕ} (U : Submodule K (Stages K (s + 1)))
    (origin : ∀ u ∈ U, u 0 = 0) (v : Stages K (s + 1)) :
    normalize U v 0 = v 0 := by
  rw [normalize_apply, Pi.sub_apply, origin _ (liftDefect U v).property, sub_zero]

/-- Lower triangularity of cleanup: zero through a physical row is enough. -/
theorem normalize_prefix_zero (U : Submodule K (Stages K s)) (v : Stages K s) (i : Fin s)
    (h : ∀ j, j ≤ i → v j = 0) : normalize U v i = 0 := by
  classical
  by_cases p : i ∈ pivots (K := K) (coordinateRows U)
  · exact normalize_pivot U v ⟨i, p⟩
  · have r : coordinateRows U i ∈ earlier (K := K) (coordinateRows U) i := by
      by_contra z
      exact p ((mem_pivots (coordinateRows U) i).mpr z)
    rw [earlier_eq_pivot_span] at r
    let Z := (Module.Dual.eval K U (liftDefect U v)).ker
    have e : Submodule.span K
        (coordinateRows U '' {j | j ∈ pivots (K := K) (coordinateRows U) ∧ j < i}) ≤ Z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change (liftDefect U v : Stages K s) j = 0
      exact (liftDefect_pivot U v ⟨j, hj.1⟩).trans (h j hj.2.le)
    have eq : (liftDefect U v : Stages K s) i = 0 := e r
    rw [normalize_apply, Pi.sub_apply, eq, h i le_rfl, sub_zero]

def StrictCausal (T : Stages K s →ₗ[K] Stages K s) : Prop :=
  ∀ i v, (∀ j, j < i → v j = 0) → T v i = 0

theorem normalize_comp_strict (U : Submodule K (Stages K s)) {T : Stages K s →ₗ[K] Stages K s}
    (strict : StrictCausal T) : StrictCausal ((normalize U).comp T) := by
  intro i v h
  apply normalize_prefix_zero
  intro j hj
  exact strict j v (fun l hl => h l (hl.trans_le hj))

theorem normalize_on_diag (U : Submodule K (Stages K s)) (x v : Stages K s) :
    normalize U (LinearMap.mulLeft K x (normalize U v)) =
      LinearMap.mulLeft K x (normalize U v) := by
  apply normalize_of_zero_pivots
  intro i
  change x i.val * normalize U v i.val = 0
  rw [normalize_pivot U v i, mul_zero]

theorem finrank_map_normalize_add {U V : Submodule K (Stages K s)} (inc : U ≤ V) :
    finrank K (V.map (normalize U)) + finrank K U = finrank K V := by
  have h := ((normalize U).domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, normalize_ker] at h
  rw [(Submodule.comapSubtypeEquivOfLe inc).finrank_eq] at h
  exact h

end
end RKResearch.Certified.Graded.Chronological
