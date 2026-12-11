module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

@[expose] public section

/-! One literal view of the four existing normalized columns.
Coordinates are ordered a,b,c in each column. The point table
keeps one column expression for its three projections. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
open SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ConstantColumns

variable {R S : Type*} [CommRing R] [CommRing S]

def columnEntry (c : Segre.Col R) (j : Fin 3) : R := ![c.a,c.b,c.c] j

def normalizedEntry (g u v : R) (i : Fin 4) (j : Fin 3) : R :=
  columnEntry (normalized g u v i) j

private theorem column_entry_map (f : R→+*S) (c : Segre.Col R) (j : Fin 3) :
    columnEntry (mapColumn f c) j=f (columnEntry c j) := by
  fin_cases j <;> rfl

theorem normalized_entry_map (f : R→+*S) (g u v : R) (i : Fin 4) (j : Fin 3) :
    f (normalizedEntry g u v i j)=normalizedEntry (f g) (f u) (f v) i j := by
  have h:=congrArg (fun c : Segre.Col S=>columnEntry c j) (normalized_map f g u v i)
  simpa only [normalizedEntry,column_entry_map] using h

def normalizedTable (g u v : R) : List (List R) :=
  let cols:=normalized g u v
  List.ofFn (fun i : Fin 4=>List.ofFn (columnEntry (cols i)))

private theorem getD_ofFn {A : Type*} {n : ℕ} (a : Fin n→A) (i : Fin n) (d : A) :
    (List.ofFn a).getD i.val d=a i := by
  have h : i.val<(List.ofFn a).length := by simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem _ _ h,List.getElem_ofFn]

/-- Read any one entry from a joint table proof without
re-evaluating the corresponding scalar exterior coordinate. -/
theorem normalized_table_lookup (g u v : R) (i : Fin 4) (j : Fin 3) :
    ((normalizedTable g u v).getD i.val []).getD j.val 0=normalizedEntry g u v i j := by
  change ((List.ofFn (fun k : Fin 4=>List.ofFn (columnEntry (normalized g u v k)))).getD i.val []).getD j.val 0=_
  rw [getD_ofFn _ i [],getD_ofFn _ j 0]
  rfl

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
