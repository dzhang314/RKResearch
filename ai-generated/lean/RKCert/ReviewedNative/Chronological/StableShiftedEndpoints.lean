module

public import RKCert.ReviewedNative.Chronological.ShiftedStartFlag
import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

public section

/-! # The moving complement is the exact guarded endpoint

After stabilization the successor of any fixed start lies in the
moving complement. Every moving endpoint has a reverse orbit, and
only its first state must be adjusted to satisfy the guard. -/

namespace RKResearch.Certified.Graded.Chronological

variable {F V U : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] {σ : F →+* F} [RingHomSurjective σ]

/-- A finite consecutive chain expressed in the initial parameter frame. -/
structure CommonFrameChain (A : V →ₛₗ[σ] U) (T : V →ₗ[F] U)
    (K : Submodule F V) (t : ℕ) (r : ℕ → V) : Prop where
  state : ∀ i ≤ t, r i ∈ K
  step : ∀ i < t, A (r (i+1)) = T (r i)

/-- Once the start-space flag has stabilized it stays fixed. -/
theorem shiftedStarts_fixed_through (A : V →ₛₗ[σ] U) (T : V →ₗ[F] U) (K : Submodule F V)
    {a t : ℕ} (ha : a ≤ t) (fixed : shiftedStarts A T K (a+1) = shiftedStarts A T K a) :
    shiftedStarts A T K t = shiftedStarts A T K a := by
  induction t, ha using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    calc
      shiftedStarts A T K (n+1) = shiftedStarts A T K (a+1) := by
        apply Submodule.ext
        intro v
        rw [mem_shiftedStarts_succ, mem_shiftedStarts_succ, ih]
      _ = _ := fixed

theorem CommonFrameChain.first_mem_shiftedStarts
    {A : V →ₛₗ[σ] U} {T : V →ₗ[F] U} {K : Submodule F V} {t : ℕ} {r : ℕ → V}
    (h : CommonFrameChain A T K t r) : r 0 ∈ shiftedStarts A T K t := by
  have mem (n j : ℕ) (jn : j+n ≤ t) : r j ∈ shiftedStarts A T K n := by
    induction n generalizing j with
    | zero => simpa only [shiftedStarts_zero] using h.state j (by omega)
    | succ n ih =>
      exact (mem_shiftedStarts_succ A T K).mpr
        ⟨h.state j (by omega), r (j+1), ih (j+1) (by omega), h.step j (by omega)⟩
  exact mem t 0 (by simp)

private theorem commonFrame_succ_mem_moving
    {A : V →ₛₗ[σ] U} {T : V →ₗ[F] U} {K S H R : Submodule F V}
    (cover : H ⊔ R = S) (sk : S ≤ K) (hdead : H ≤ T.ker)
    (visible : Disjoint K A.ker) (image : R.map A = R.map T)
    {x y : V} (xs : x ∈ S) (yk : y ∈ K) (step : A y = T x) :
    y ∈ R := by
  have deadImage : H.map T = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact (Submodule.mem_bot F).mpr (LinearMap.mem_ker.mp (hdead hv))
  have same : S.map T = R.map A := by
    rw [← cover, Submodule.map_sup, deadImage, bot_sup_eq, image]
  have target : A y ∈ R.map A := by
    rw [step, ← same]
    exact Submodule.mem_map_of_mem xs
  obtain ⟨z,zr,eq⟩ := Submodule.mem_map.mp target
  have zk : z ∈ K := sk (cover ▸ (le_sup_right : R ≤ H ⊔ R) zr)
  exact (LinearMap.disjoint_ker_iff_injOn.mp visible zk yk eq) ▸ zr

/-- Every noninitial state of a common-frame chain from the fixed
start space is in the moving complement. -/
theorem CommonFrameChain.mem_moving_of_positive
    {A : V →ₛₗ[σ] U} {T : V →ₗ[F] U} {K S H R : Submodule F V}
    {t : ℕ} {r : ℕ → V} (chain : CommonFrameChain A T K t r)
    (first : r 0 ∈ S) (cover : H ⊔ R = S) (sk : S ≤ K) (hdead : H ≤ T.ker)
    (visible : Disjoint K A.ker) (image : R.map A = R.map T)
    (i : ℕ) (pos : 0 < i) (paid : i ≤ t) : r i ∈ R := by
  have move (j : ℕ) (hj : j+1 ≤ t) : r (j+1) ∈ R := by
    induction j with
    | zero =>
      exact commonFrame_succ_mem_moving cover sk hdead visible image
        first (chain.state _ hj) (chain.step 0 (by omega))
    | succ j ih =>
      have prev := ih (by omega)
      exact commonFrame_succ_mem_moving cover sk hdead visible image
        (cover ▸ (le_sup_right : R ≤ H ⊔ R) prev) (chain.state _ hj) (chain.step _ (by omega))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  exact move j paid

/-- Reverse a moving-endpoint orbit, adjusting only the first state
to satisfy the guard. There is at least one step, so the final
state is not changed by that adjustment. -/
theorem exists_guarded_commonFrameChain_to_moving
    {A : V →ₛₗ[σ] U} {T : V →ₗ[F] U} {K H R guard : Submodule F V}
    (rk : R ≤ K) (hk : H ≤ K) (hdead : H ≤ T.ker)
    (compl : IsCompl guard H) (image : R.map A = R.map T)
    {t : ℕ} (positive : 0 < t) {z : V} (hz : z ∈ R) :
    ∃ r : ℕ → V, CommonFrameChain A T K t r ∧ r 0 ∈ guard ∧ r t = z := by
  classical
  have previous (v : R) : ∃ u : R, T u = A v := by
    have next : A v ∈ R.map A := Submodule.mem_map_of_mem v.property
    rw [image] at next
    obtain ⟨x,hx,eq⟩ := Submodule.mem_map.mp next
    exact ⟨⟨x,hx⟩,eq⟩
  let back (v : R) := (previous v).choose
  have backEq (v : R) : T (back v) = A v := (previous v).choose_spec
  let orbit (i : ℕ) : R := back^[t-i] ⟨z,hz⟩
  have orbitStep (i : ℕ) (hi : i < t) : A (orbit (i+1)) = T (orbit i) := by
    have eq : t-i = (t-(i+1)).succ := by omega
    have link : orbit i = back (orbit (i+1)) := by
      dsimp only [orbit]
      rw [eq, Function.iterate_succ_apply']
    rw [link, backEq]
  have hsum : (orbit 0 : V) ∈ H ⊔ guard := compl.symm.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨h, hh, w, hw, first⟩ := Submodule.mem_sup.mp hsum
  have wk : w ∈ K := by
    have e : w = (orbit 0 : V)-h := (eq_sub_iff_add_eq).mpr
      ((add_comm w h).trans first)
    rw [e]
    exact K.sub_mem (rk (orbit 0).property) (hk hh)
  have tw : T w = T (orbit 0) := by
    rw [← first, map_add, LinearMap.mem_ker.mp (hdead hh), zero_add]
  let r (i : ℕ) := if i=0 then w else (orbit i : V)
  refine ⟨r, ⟨?_,?_⟩, ?_, ?_⟩
  · intro i _
    by_cases zi : i=0
    · simpa only [r,zi,ite_true] using wk
    · simpa only [r,zi,ite_false] using rk (orbit i).property
  · intro i hi
    by_cases zi : i=0
    · subst i
      simpa only [r, add_zero, zero_add, Nat.one_ne_zero, ite_false, ite_true, tw] using
        orbitStep 0 positive
    · simpa only [r,zi,Nat.succ_ne_zero,ite_false] using orbitStep i hi
  · simpa only [r,ite_true] using hw
  · simp [r, Nat.ne_of_gt positive, orbit]

/-- Guarded chains from the fixed start space are determined by
their final state. Earlier moving transitions are injective, and
the guard removes the remaining dead direction at the head. -/
theorem CommonFrameChain.eq_of_same_guarded_end
    {A : V →ₛₗ[σ] U} {T : V →ₗ[F] U} {K S H R guard : Submodule F V}
    {t : ℕ} {r s : ℕ → V} (chainR : CommonFrameChain A T K t r)
    (chainS : CommonFrameChain A T K t s) (firstR : r 0 ∈ S) (firstS : s 0 ∈ S)
    (guardR : r 0 ∈ guard) (guardS : s 0 ∈ guard)
    (cover : H ⊔ R = S) (sk : S ≤ K) (hdead : S ⊓ T.ker = H)
    (visible : Disjoint K A.ker) (tVisible : Disjoint R T.ker)
    (image : R.map A = R.map T) (sep : Disjoint guard H) (endEq : r t = s t)
    (i : ℕ) (it : i ≤ t) : r i = s i := by
  have dead : H ≤ T.ker := hdead ▸ inf_le_right
  refine @Nat.decreasingInduction' _ _ (fun j => r j = s j) ?_ it endEq
  intro j jt _ next
  have e : T (r j) = T (s j) := by rw [← chainR.step j jt, ← chainS.step j jt, next]
  by_cases jz : j = 0
  · subst j
    apply sub_eq_zero.mp
    have ht : r 0 - s 0 ∈ T.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, e, sub_self]
    exact Submodule.disjoint_def.mp sep _ (guard.sub_mem guardR guardS)
      (hdead ▸ ⟨S.sub_mem firstR firstS, ht⟩)
  · have jpos := Nat.pos_of_ne_zero jz
    have hr := chainR.mem_moving_of_positive firstR cover sk dead visible image j jpos jt.le
    have hs := chainS.mem_moving_of_positive firstS cover sk dead visible image j jpos jt.le
    exact (LinearMap.disjoint_ker_iff_injOn.mp tVisible) hr hs e

end RKResearch.Certified.Graded.Chronological
