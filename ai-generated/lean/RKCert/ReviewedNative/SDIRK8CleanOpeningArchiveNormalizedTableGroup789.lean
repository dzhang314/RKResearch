module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableRead
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.GetD

@[expose] public section

/-! Exactly three shared scalar table checks, at g=7,8,9.
The full four-column table is checked once at each point.
No normalized cofactor or determinant is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable

def point789Arg (i : Fin 3) : ZMod 1031 := ((7+i.val:ℕ):ZMod 1031)

def point789Data : List (List (List (ZMod 1031))) := [
  [[30,440,1015],[676,253,375],[405,783,847],[779,265,794]],
  [[97,562,748],[575,912,132],[659,415,369],[505,905,313]],
  [[149,523,82],[36,742,267],[869,636,53],[662,399,985]]]

theorem normalized_group_789 :
    List.ofFn (fun i : Fin 3=>normalizedTable (point789Arg i) 559 2)=point789Data := by
  decide

theorem normalized_table_point_789 (i : Fin 3) :
    normalizedTable (point789Arg i) 559 2=point789Data.getD i.val [] := by
  have hi : i.val<(List.ofFn (fun k : Fin 3=>normalizedTable (point789Arg k) 559 2)).length := by
    simpa only [List.length_ofFn] using i.isLt
  have h:=congrArg (fun a : List (List (List (ZMod 1031)))=>a.getD i.val []) normalized_group_789
  rw [List.getD_eq_getElem _ _ hi,List.getElem_ofFn] at h
  exact h

theorem normalized_entry_point_789 (i : Fin 3) (c : Fin 4) (j : Fin 3) :
    normalizedEntry (point789Arg i) 559 2 c j=
      ((point789Data.getD i.val []).getD c.val []).getD j.val 0 := by
  rw [←normalized_table_lookup,normalized_table_point_789]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
