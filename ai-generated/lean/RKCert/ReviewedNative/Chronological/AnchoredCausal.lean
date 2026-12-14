module

public import RKCert.ReviewedNative.Chronological.AnchoredWindow
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {K : Type*} [Field K] {s d k e : ℕ}
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin (d + 1) → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin d, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin d, E k.succ - T (E k.castSucc) ∈ V)
    (origin : ∀ v ∈ V, v 0 = 0) (nz : E 0 0 ≠ 0)
    (seed : ((d+1 : ℕ) : K) • T (E (Fin.last d)) - LinearMap.mulLeft K x (E (Fin.last d)) ∈ V)
    (gap : e = 0 ∨ e = 1 ∧ StrictCausal T)

include inc weak sep closedT closedC clock prim origin nz seed gap

/-- One compression witness gives the anchored rank jump at gap zero
under weak causality, or gap one under strict causality. -/
theorem telescope_causal_rank_jump
    (width : 2*k*(k-e) + k + e ≤ d+1) :
    finrank K U + k ≤ finrank K V := by
  obtain ⟨P, lower, strict, first, last⟩ := causal_residualBand_exists U V inc T weak x E sep
    closedT closedC clock prim
  have tri (i j : Fin (d+1)) (h : i.val < j.val + e) : P.B i j = 0 := by
    rcases gap with rfl | ⟨rfl, causal⟩
    · exact lower i j (by omega)
    · exact strict causal i j (by omega)
  have zero := (first (fun u hu => origin u (inc hu)) nz).2 origin
  have jump := P.rank_of_telescope_width (by omega : e ≤ 1) width tri zero (last seed)
  have le := Submodule.finrank_mono inc
  omega

/-- Previous causal threshold, keeping the original interface. -/
theorem anchored_causal_rank_jump
    (width : 2*k*(k-e) + (k-1)*(k-1) + e < d+1 + (k-e-1).choose 2) :
    finrank K U + k ≤ finrank K V := by
  exact telescope_causal_rank_jump U V inc T weak x E sep closedT closedC clock prim origin nz seed
    gap (ResidualBand.telescope_of_anchored_test width)

end RKResearch.Certified.Graded.Chronological
