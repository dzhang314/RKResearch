module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableCandidates
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.OfFn

@[expose] public section

/-! Point-table comparisons only at the literal range 4–6.
The candidate side is Horner in the single reusable coefficient table. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable

def group46Arg (i : Fin 3) : ZMod 1031 := ((4+i.val:ℕ):ZMod 1031)

theorem normalized_group_46_candidate :
    List.ofFn (fun i : Fin 3=>normalizedTable (group46Arg i) 559 2)=
      List.ofFn (fun i : Fin 3=>candidateTable (group46Arg i)) := by
  decide

theorem normalized_table_point_46_candidate (i : Fin 3) :
    normalizedTable (group46Arg i) 559 2=candidateTable (group46Arg i) :=
  congrFun (List.ofFn_injective normalized_group_46_candidate) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
