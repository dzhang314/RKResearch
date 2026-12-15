module

public import RKCert.ReviewedNative.Chronological.RationalShiftDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The proper-clock degree cap

On rational rows modulo regular rows, each clock row is an
eigenvector for the twisted transfer. The product over distinct
clock labels kills their span. On a row divided by X, apply its own
factor first; the multiplier then has degree -2, and the factors
for other labels preserve that degree. -/

namespace RKResearch.Certified.Graded.Chronological

open scoped BigOperators

variable {K β : Type*} [Field K]

private theorem regular_add {x y : RatFunc K} (hx : x.intDegree ≤ 0) (hy : y.intDegree ≤ 0) :
    (x+y).intDegree ≤ 0 := by
  by_cases zy : y = 0
  · simpa [zy] using hx
  by_cases zz : x+y = 0
  · simp [zz]
  have h : (x+y).intDegree ≤ max x.intDegree y.intDegree := by
    solve_by_elim only [RatFunc.intDegree_add_le, zy, zz]
  exact h.trans (max_le hx hy)

private theorem regular_mul {x y : RatFunc K} (hx : x.intDegree ≤ 0) (hy : y.intDegree ≤ 0) :
    (x*y).intDegree ≤ 0 := by
  by_cases zx : x = 0
  · simp [zx]
  by_cases zy : y = 0
  · simp [zy]
  rw [RatFunc.intDegree_mul zx zy]
  exact add_nonpos hx hy

/-- The ground-field subspace of rational rows with no pole at infinity. -/
noncomputable def regularRationalRows (K β : Type*) [Field K] : Submodule K (β → RatFunc K) where
  carrier := {v | ∀ j, (v j).intDegree ≤ 0}
  zero_mem' := by simp
  add_mem' := fun hx hy j => regular_add (hx j) (hy j)
  smul_mem' := fun c x hx j => by
    change (c • x j).intDegree ≤ 0
    rw [RatFunc.smul_eq_C_mul]
    exact regular_mul (by simp) (hx j)

local notation "W" => regularRationalRows K β
local notation "Rows" => β → RatFunc K

@[simp] theorem mem_regularRationalRows (v : Rows) :
    v ∈ W ↔ ∀ j, (v j).intDegree ≤ 0 := Iff.rfl

private theorem rat_smul_mem {h : RatFunc K} (hh : h.intDegree ≤ 0) {v : Rows} (hv : v ∈ W) :
    h • v ∈ W := fun j => regular_mul hh (hv j)

private noncomputable def clockFactor (L : Rows →ₗ[K] Rows) (c : K) : Rows →ₗ[K] Rows :=
  L - c • LinearMap.id

private noncomputable def clockFactors (L : Rows →ₗ[K] Rows) : List K → Rows →ₗ[K] Rows
  | [] => LinearMap.id
  | c :: cs => (clockFactors L cs).comp (clockFactor L c)

private theorem clockFactor_regular {L : Rows →ₗ[K] Rows}
    (preserve : ∀ v ∈ W, L v ∈ W) (c : K) {v : Rows} (hv : v ∈ W) :
    clockFactor L c v ∈ W := (W).sub_mem (preserve v hv) ((W).smul_mem c hv)

private theorem clockFactors_regular {L : Rows →ₗ[K] Rows}
    (preserve : ∀ v ∈ W, L v ∈ W) (cs : List K) {v : Rows} (hv : v ∈ W) :
    clockFactors L cs v ∈ W := by
  induction cs generalizing v with
  | nil => exact hv
  | cons c cs ih => exact ih (clockFactor_regular preserve c hv)

private theorem telescope_mem {u v w : Rows} (h : u-v ∈ W) (h' : v-w ∈ W) : u-w ∈ W := by
  simpa only [sub_add_sub_cancel] using (W).add_mem h h'

private theorem clockFactors_kill {L : Rows →ₗ[K] Rows}
    (preserve : ∀ v ∈ W, L v ∈ W) {v : Rows} {ξ : K}
    (eig : clockFactor L ξ v ∈ W) (cs : List K) (hit : ξ ∈ cs) :
    clockFactors L cs v ∈ W := by
  induction cs with
  | nil => simp at hit
  | cons c cs ih =>
    rcases List.mem_cons.mp hit with rfl | tail
    · exact clockFactors_regular preserve cs eig
    have err : clockFactor L c v - (ξ-c) • v ∈ W := by
      have eq : clockFactor L c v - (ξ-c) • v = clockFactor L ξ v := by
        change (L v - c • v) - (ξ-c) • v = L v - ξ • v
        rw [sub_smul, sub_sub_sub_cancel_right]
      rw [eq]
      exact eig
    have after := clockFactors_regular preserve cs err
    have small := (W).smul_mem (ξ-c) (ih tail)
    change clockFactors L cs (clockFactor L c v - (ξ-c) • v) ∈ W at after
    rw [map_sub, map_smul] at after
    change clockFactors L cs (clockFactor L c v) ∈ W
    simpa only [sub_add_cancel] using (W).add_mem after small

private noncomputable def twistedMultiplier (ξ c : K) (h : RatFunc K) : RatFunc K :=
  RatFunc.C ξ * parameterShift (1 : K) h - RatFunc.C c * h

private theorem clockFactor_multiplier_error {L : Rows →ₗ[K] Rows}
    (twist : ∀ (h : RatFunc K) (v : Rows), L (h • v) = parameterShift (1 : K) h • L v)
    {v : Rows} {ξ : K} (eig : clockFactor L ξ v ∈ W)
    (c : K) {h : RatFunc K} (hh : h.intDegree ≤ 0) :
    clockFactor L c (h • v) - twistedMultiplier ξ c h • v ∈ W := by
  have eq : clockFactor L c (h • v) - twistedMultiplier ξ c h • v =
      parameterShift (1 : K) h • clockFactor L ξ v := by
    change (L (h • v) - c • (h • v)) - twistedMultiplier ξ c h • v =
      parameterShift (1 : K) h • (L v - ξ • v)
    rw [twist]
    funext j
    simp only [twistedMultiplier, Pi.sub_apply, Pi.smul_apply, RatFunc.smul_eq_C_mul, smul_eq_mul]
    ring
  rw [eq]
  exact rat_smul_mem (by rwa [parameterShift_intDegree]) eig

private theorem clockFactors_keep_multiplier {L : Rows →ₗ[K] Rows}
    (preserve : ∀ v ∈ W, L v ∈ W)
    (twist : ∀ (h : RatFunc K) (v : Rows), L (h • v) = parameterShift (1 : K) h • L v)
    {v : Rows} {ξ : K} (eig : clockFactor L ξ v ∈ W)
    (cs : List K) (away : ∀ c ∈ cs, ξ ≠ c)
    (h : RatFunc K) (h0 : h ≠ 0) (hd : h.intDegree = -2) :
    ∃ h' : RatFunc K, h' ≠ 0 ∧ h'.intDegree = -2 ∧
      clockFactors L cs (h • v) - h' • v ∈ W := by
  induction cs generalizing h with
  | nil =>
    refine ⟨h, h0, hd, ?_⟩
    change h • v - h • v ∈ W
    rw [sub_self]
    exact (W).zero_mem
  | cons c cs ih =>
    let m := twistedMultiplier ξ c h
    have hne := away c (List.mem_cons_self ..)
    have away' : ∀ y ∈ cs, ξ ≠ y := fun y hy => away y (List.mem_cons_of_mem _ hy)
    have hm : m ≠ 0 ∧ m.intDegree = h.intDegree := parameterShift_distinct_clock_factor 1 ξ c hne h h0
    obtain ⟨h', h0', hd', hstep⟩ := ih away' m hm.1 (hm.2.trans hd)
    have fac := clockFactor_multiplier_error twist eig c (h := h) (by omega)
    have fac' := clockFactors_regular preserve cs fac
    have step : clockFactors L cs (clockFactor L c (h • v)) - clockFactors L cs (m • v) ∈ W := by
      simpa only [map_sub] using fac'
    exact ⟨h', h0', hd', telescope_mem step hstep⟩

private theorem first_clock_multiplier (ξ : K) (proper : ξ ≠ 0) :
    let h := twistedMultiplier ξ ξ ((RatFunc.X : RatFunc K)⁻¹)
    h ≠ 0 ∧ h.intDegree = -2 := by
  let x : RatFunc K := RatFunc.X
  have x0 : x ≠ 0 := RatFunc.X_ne_zero
  have d1 : (x+1).intDegree = 1 := by
    have eq : parameterShift (1 : K) x = x+1 := by
      rw [show x = RatFunc.X from rfl, parameterShift_X, map_one]
    rw [← eq, parameterShift_intDegree, show x = RatFunc.X from rfl, RatFunc.intDegree_X]
  have xp : x+1 ≠ 0 := by
    intro eq
    simp [eq] at d1
  have c0 : RatFunc.C ξ ≠ 0 := by
    simpa only [map_zero] using (RatFunc.C_injective (K := K)).ne proper
  have eq : twistedMultiplier ξ ξ x⁻¹ = -RatFunc.C ξ / (x*(x+1)) := by
    have shift : parameterShift (1 : K) x = x+1 := by
      rw [show x = RatFunc.X from rfl, parameterShift_X, map_one]
    rw [twistedMultiplier, map_inv₀, shift]
    field_simp
    ring
  change twistedMultiplier ξ ξ x⁻¹ ≠ 0 ∧ (twistedMultiplier ξ ξ x⁻¹).intDegree = -2
  rw [eq]
  refine ⟨div_ne_zero (neg_ne_zero.mpr c0) (mul_ne_zero x0 xp), ?_⟩
  rw [RatFunc.intDegree_div (neg_ne_zero.mpr c0) (mul_ne_zero x0 xp),
    RatFunc.intDegree_neg, RatFunc.intDegree_C, RatFunc.intDegree_mul x0 xp, d1,
    show x = RatFunc.X from rfl, RatFunc.intDegree_X]
  decide

/-- A proper-clock row grows at most quadratically. The twisted
transfer preserves regular rows; the shift error makes each row
an eigenvector modulo that subspace. The primitive constraint is
the actual span condition on that same quotient, not a second
eigenvector assumption. -/
theorem properClock_intDegree_le_two {ι : Type*} [Fintype ι]
    (L : Rows →ₗ[K] Rows) (clock : ι → K) (r : ι → Rows)
    (preserve : ∀ v ∈ W, L v ∈ W)
    (twist : ∀ (h : RatFunc K) (v : Rows), L (h • v) = parameterShift (1 : K) h • L v)
    (shiftError : ∀ i, L (r i) - clock i • r i ∈ W)
    (primitiveSpan : ∀ i, clock i ≠ 0 → ∃ coeff : ι → K,
      (RatFunc.X : RatFunc K)⁻¹ • r i - ∑ k, coeff k • r k ∈ W)
    (i : ι) (proper : clock i ≠ 0) :
    ∀ j, (r i j).intDegree ≤ 2 := by
  classical
  let ξ := clock i
  let cs := ((Finset.univ.image clock).erase ξ).toList
  let steps := ξ :: cs
  have away : ∀ c ∈ cs, ξ ≠ c := by
    intro c hc
    have h : c ∈ (Finset.univ.image clock).erase ξ := by simpa [cs] using hc
    exact (Finset.mem_erase.mp h).1.symm
  have hit (k : ι) : clock k ∈ steps := by
    by_cases h : clock k = ξ
    · exact List.mem_cons.mpr (Or.inl h)
    · apply List.mem_cons.mpr
      right
      change clock k ∈ ((Finset.univ.image clock).erase ξ).toList
      rw [Finset.mem_toList]
      exact Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
  have kills (k : ι) : clockFactors L steps (r k) ∈ W :=
    clockFactors_kill preserve (shiftError k) steps (hit k)
  obtain ⟨coeff, hcoeff⟩ := primitiveSpan i proper
  let init : Rows := (RatFunc.X : RatFunc K)⁻¹ • r i
  have killsInit : clockFactors L steps init ∈ W := by
    have h := clockFactors_regular preserve steps hcoeff
    rw [map_sub] at h
    have h' : clockFactors L steps (∑ k, coeff k • r k) ∈ W := by
      rw [map_sum]
      exact (W).sum_mem (fun k _ => by rw [map_smul]; exact (W).smul_mem _ (kills k))
    simpa only [sub_add_cancel, init] using (W).add_mem h h'
  let h := twistedMultiplier ξ ξ ((RatFunc.X : RatFunc K)⁻¹)
  have hprop : h ≠ 0 ∧ h.intDegree = -2 := first_clock_multiplier ξ proper
  obtain ⟨h', hnz, hd, ht⟩ :=
    clockFactors_keep_multiplier preserve twist (shiftError i) cs away h hprop.1 hprop.2
  have started : clockFactor L ξ init - h • r i ∈ W :=
    clockFactor_multiplier_error twist (shiftError i) ξ (by
      rw [RatFunc.intDegree_inv, RatFunc.intDegree_X]
      decide)
  have later := clockFactors_regular preserve cs started
  rw [map_sub] at later
  have err : clockFactors L steps init - h' • r i ∈ W := telescope_mem later ht
  have reg : h' • r i ∈ W := by
    simpa only [sub_sub_cancel] using (W).sub_mem killsInit err
  intro j
  by_cases z : r i j = 0
  · simp [z]
  have bound := reg j
  change (h'*r i j).intDegree ≤ 0 at bound
  rw [RatFunc.intDegree_mul hnz z, hd] at bound
  omega

end RKResearch.Certified.Graded.Chronological
