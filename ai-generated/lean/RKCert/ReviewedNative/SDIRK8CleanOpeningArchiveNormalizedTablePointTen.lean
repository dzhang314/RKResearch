module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableRead
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! A single scalar point at g=10. The joint table proves the
four literal columns and their signs, in field order (a,b,c).
No cofactor or determinant is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable

def pointTenData : List (List (ZMod 1031)) := [[877,763,711],[692,718,131],[803,217,1001],[681,72,618]]

theorem normalized_point_ten :
    normalizedTable (10:ZMod 1031) 559 2=pointTenData := by
  decide

theorem normalized_entry_point_ten (i : Fin 4) (j : Fin 3) :
    normalizedEntry (10:ZMod 1031) 559 2 i j=(pointTenData.getD i.val []).getD j.val 0 := by
  rw [←normalized_table_lookup,normalized_point_ten]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
