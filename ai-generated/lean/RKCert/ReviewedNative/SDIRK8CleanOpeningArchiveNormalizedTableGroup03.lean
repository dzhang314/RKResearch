module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableCandidates
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.OfFn

@[expose] public section

/-! Point-table comparisons only at the literal range 0–3.
The candidate side is Horner in the single reusable coefficient table. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable

def group03Arg (i : Fin 4) : ZMod 1031 := (i.val:ZMod 1031)

theorem normalized_group_03_candidate :
    List.ofFn (fun i : Fin 4=>normalizedTable (group03Arg i) 559 2)=
      List.ofFn (fun i : Fin 4=>candidateTable (group03Arg i)) := by
  decide

theorem normalized_table_point_03_candidate (i : Fin 4) :
    normalizedTable (group03Arg i) 559 2=candidateTable (group03Arg i) :=
  congrFun (List.ofFn_injective normalized_group_03_candidate) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
