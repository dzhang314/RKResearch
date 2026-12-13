module

public import RKCert.ReviewedNative.TwoSeedRank
public import RKCert.ReviewedNative.GradedDefects
public import RKCert.ReviewedNative.DIRKSeedReduction

public section

/-! # Native DIRK forward-rank gain with both actual seeds

A paid probe excludes the clock column in the shared plateau argument.
No characteristic-zero, distinct-node, or nonzero-diagonal assumption
is needed. The forcing theorem is imported, not repeated. -/
namespace RKResearch.Certified.Graded
open Module
open scoped Matrix

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The two-seed plateau argument only needs a paid probe of the excluded
clock column. The inclusions and seed memberships can be supplied by
any actual defect filtration. -/
theorem dirk_forward_lt_succ_of_paid_probe (ha : A.IsLowerTriangular)
    (quad : HasQuadratureOrder p b (nodes A)) (paidNode : 2≤p)
    {U W : Submodule K (Fin s → K)}
    (inc : U ≤ W) (nextA : U ≤ W.comap (mat A)) (nextC : U ≤ W.comap (diag (nodes A)))
    (seed₂ : monomialStageDefect A 1 ∈ W) (seed₃ : monomialStageDefect A 2 ∈ W)
    (probeZero : U ≤ (probe A b 0).ker) : U < W := by
  refine RKCert.ReviewedNative.RankFlags.strict_of_two_seed_forcing (target:=nodes A)
    inc nextA nextC seed₂ seed₃ ?_ (forward_dirk_seeds_force_nodes ha)
  intro hn
  have zero := probeZero hn
  change probe A b 0 (nodes A) = 0 at zero
  have paid : ((2:ℕ):K) * probe A b 0 (nodes A) = 1 := by
    simpa only [probe, row_apply, pow_zero, mul_one, pow_one] using quad 1 paidNode
  rw [zero,mul_zero] at paid
  exact zero_ne_one paid

/-- A true DIRK defect flag cannot stall after degree two at a paid level.
The index (j+1) is paid; no moment assumption at (j+2) is used. -/
theorem dirk_forward_zeroSpace_lt_succ (ha : A.IsLowerTriangular) (ho : HasOrder p A b)
    {j : ℕ} (hj : 2≤j) (pay : j+1≤p) :
    zeroSpace A j < zeroSpace A (j+1) :=
  dirk_forward_lt_succ_of_paid_probe ha ho.hasQuadratureOrder (by omega)
    (zeroSpace_mono A (Nat.le_succ _)) (mat_zeroSpace ho j pay) (diag_zeroSpace A j)
    (zeroSpace_mono A (by omega : 2≤j+1) (monomialStageDefect_mem A 1))
    (zeroSpace_mono A (by omega : 3≤j+1) (monomialStageDefect_mem A 2))
    (probe_zeroSpace (j:=j) (k:=0) ho (by omega))

theorem dirk_forward_zeroSpace_rank_floor (ha : A.IsLowerTriangular) (ho : HasOrder p A b)
    {q : ℕ} (hq : 2≤q) (pay : q≤p) :
    q-2≤finrank K (zeroSpace A q) ∧
      (monomialStageDefect A 1≠0 → q-1≤finrank K (zeroSpace A q)) := by
  have gain := RKCert.ReviewedNative.RankFlags.finrank_gain_of_steps (zeroSpace A) hq
    (fun j hj jq => dirk_forward_zeroSpace_lt_succ ha ho hj (by omega))
  refine ⟨by omega, ?_⟩
  intro nz
  have pos : 0<finrank K (zeroSpace A 2) := by
    by_contra notPos
    have eq : zeroSpace A 2=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply nz
    have mem := monomialStageDefect_mem A 1
    change monomialStageDefect A 1∈zeroSpace A 2 at mem
    rwa [eq, Submodule.mem_bot] at mem
  omega

/-- Exact grade-three forward lower ranks required by the native p15
rank budget: one always, an additional direction when the quadratic
stage defect does not vanish. -/
theorem dirk_forward_rank_three (ha : A.IsLowerTriangular) (ho : HasOrder p A b)
    (pay : 3≤p) : 1≤finrank K (zeroSpace A 3) ∧
      (monomialStageDefect A 1≠0 → 2≤finrank K (zeroSpace A 3)) := by
  simpa using dirk_forward_zeroSpace_rank_floor ha ho (q:=3) (by decide) pay

end RKResearch.Certified.Graded

#print axioms RKCert.ReviewedNative.RankFlags.strict_of_two_seed_forcing
#print axioms RKCert.ReviewedNative.RankFlags.finrank_gain_of_steps
#print axioms RKResearch.Certified.Graded.dirk_forward_zeroSpace_lt_succ
#print axioms RKResearch.Certified.Graded.dirk_forward_rank_three
