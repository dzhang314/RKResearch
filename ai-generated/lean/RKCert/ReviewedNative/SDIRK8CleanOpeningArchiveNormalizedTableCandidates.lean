module

public import RKCert.ReviewedNative.IntegerPolyRootReplay
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The twelve candidate coefficient lists at U=559,V=2.
These are data only until compared with the literal scalar reads. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
open IntegerPolyRootReplay

def candidateCoeffs : Fin 4→Fin 3→ZP :=
  ![
    ![[0,136,505,626,987,491,283,559,372,160,761],[0,737,817,36,708,482,211,574,846,540],[0,952,617,130,177,548,103,911,792,270]],
    ![[0,106,471,221,453,373,410,407,815,703,996],[0,347,671,254,409,310,925,175,158,70],[0,742,263,101,771,196,1018,685,243,35]],
    ![[0,0,0,0,594,98,318,469,954,340,98],[0,0,0,0,785,144,772,195,302,835],[0,0,0,0,34,96,998,650,400,933]],
    ![[0,0,0,0,372,363,97,11,769,772,280],[0,0,0,0,627,1024,209,420,378,471],[0,0,0,0,542,339,775,225,953,751]]]

theorem candidate_length (i : Fin 4) (j : Fin 3) :
    (candidateCoeffs i j).length≤11 := by
  fin_cases i <;> fin_cases j <;> decide

variable {R : Type*} [CommRing R]

def candidateEntry (g : R) (i : Fin 4) (j : Fin 3) : R :=
  IntegerPolyRootReplay.eval (candidateCoeffs i j) g

def candidateTable (g : R) : List (List R) :=
  List.ofFn (fun i : Fin 4=>List.ofFn (candidateEntry g i))

private theorem candidate_getD_ofFn {A : Type*} {n : ℕ}
    (a : Fin n→A) (i : Fin n) (d : A) : (List.ofFn a).getD i.val d=a i := by
  have h : i.val<(List.ofFn a).length := by simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem _ _ h,List.getElem_ofFn]

theorem candidate_table_lookup (g : R) (i : Fin 4) (j : Fin 3) :
    ((candidateTable g).getD i.val []).getD j.val 0=candidateEntry g i j := by
  unfold candidateTable
  rw [candidate_getD_ofFn _ i [],candidate_getD_ofFn _ j 0]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NormalizedTable
