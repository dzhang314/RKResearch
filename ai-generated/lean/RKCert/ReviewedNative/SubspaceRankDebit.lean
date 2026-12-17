module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace RKResearch.Certified.RankDebit

open Module

/-- A subspace killed by the readout and the observed rank of another
subspace both consume dimension in any common finite-dimensional container. -/
theorem finrank_add_finrank_map_le_of_le_ker
    {K X Y : Type*} [DivisionRing K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (R : X →ₗ[K] Y)
    {V U W : Submodule K X} [FiniteDimensional K V]
    (hU : U ≤ V) (hW : W ≤ V) (hzero : W ≤ R.ker) :
    finrank K W + finrank K (U.map R) ≤ finrank K V := by
  let r := R.domRestrict V
  have hker : W.comap V.subtype ≤ r.ker := by
    rw [show r.ker = R.ker.comap V.subtype from LinearMap.ker_domRestrict V R]
    exact Submodule.comap_mono hzero
  have hrange : U.map R ≤ r.range := by
    simpa only [r, LinearMap.range_domRestrict] using Submodule.map_mono (f := R) hU
  rw [← (Submodule.comapSubtypeEquivOfLe hW).finrank_eq, ← r.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono hrange) (Submodule.finrank_mono hker)

end RKResearch.Certified.RankDebit
