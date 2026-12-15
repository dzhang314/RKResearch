module

import RKCert.ReviewedNative.Chronological.Band

open Module RKResearch.Certified.Graded.Chronological

#check @exists_proportional_mod_of_line_steps
#print axioms exists_proportional_mod_of_line_steps

variable {K : Type*} [Field K] {s : ℕ}
  {U V W : Submodule K (Stages K s)}
  {T : Stages K s →ₗ[K] Stages K s} {x : Stages K s}

local notation "Z" => LinearMap.mulLeft K x

/-- At the lower filtration grade, both primitive and clock have their
own membership premise. Only the clock must exit the middle grade to
choose a scalar; if it does not, its normalized advance is exact. -/
example (hUV : U ≤ V) (hVW : V ≤ W)
    (dimUV : finrank K V ≤ finrank K U + 1) (dimVW : finrank K W ≤ finrank K V + 1)
    (hTU : U ≤ V.comap T) (hZU : U ≤ V.comap Z)
    (hTV : V ≤ W.comap T) (hZV : V ≤ W.comap Z) :
    (∀ e : Stages K s, normalize V (Z e) = Z (normalize V e)) ∨
      ∃ μ : K, ∀ e f : Stages K s, f - T e ∈ V →
        normalize V f - normalize V (T (normalize V e)) =
          μ • (normalize V (Z e) - Z (normalize V e)) := by
  classical
  by_cases h : ∃ w ∈ V, Z w ∉ V
  · obtain ⟨w, hw, exit⟩ := h
    obtain ⟨μ, common⟩ :=
      exists_proportional_mod_of_line_steps hUV hVW dimUV dimVW hTU hZU hTV hZV hw exit
    refine Or.inr ⟨μ, fun e f paid => ?_⟩
    have read : normalize V f = normalize V (T e) := by
      have ker : f - T e ∈ (normalize V).ker := by rwa [normalize_ker]
      have zero := LinearMap.mem_ker.mp ker
      simpa only [map_sub, sub_eq_zero] using zero
    have same : normalize V (T (e - normalize V e)) =
        μ • normalize V (Z (e - normalize V e)) := by
      let d := e - normalize V e
      have ker : T d - μ • Z d ∈ (normalize V).ker := by
        rw [normalize_ker]
        exact common (sub_normalize_mem V e)
      have zero := LinearMap.mem_ker.mp ker
      rw [map_sub, map_smul, sub_eq_zero] at zero
      exact zero
    calc
      _ = normalize V (T (e - normalize V e)) := by rw [read, map_sub, map_sub]
      _ = μ • normalize V (Z (e - normalize V e)) := same
      _ = _ := by rw [map_sub, map_sub, normalize_on_diag]
  · refine Or.inl (fun e => ?_)
    have stayed : Z (e - normalize V e) ∈ V := by
      by_contra bad
      exact h ⟨_, sub_normalize_mem V e, bad⟩
    have ker : Z (e - normalize V e) ∈ (normalize V).ker := by rwa [normalize_ker]
    have zero := LinearMap.mem_ker.mp ker
    rw [map_sub, map_sub, normalize_on_diag, sub_eq_zero] at zero
    exact zero
