module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueHeadTailRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38WordHeadFactor
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38WordExpr
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Only shallow opening prefactors and the final factored
scalar, after the recorded suffix has been checked. The
literal physical deck comparison is a separate theorem. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut ArchiveQ0
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)

local instance : Fact (1<1031) := ⟨by decide⟩

def i38CubicHeadE (i : Fin 3) : I38ResidueCubic :=
  i38CubicPack (i38ResidueReplayE.getD i.val (0,0,0))

def i38CubicHeadO (i : Fin 3) : I38ResidueCubic :=
  i38CubicPack (i38ResidueReplayO.getD i.val (0,0,0))

def i38CubicHeadQ (j : Fin 4) : I38ResidueCubic :=
  i38CubicPack ((i38ResidueReplayQ.getD j.val []).getD 0 (0,0,0))

theorem i38_cubic_head_e_checked (i : Fin 3) :
    historicalOrdinaryE i38CubicA (1:I38ResidueCubic) i38CubicHeadDeck i=i38CubicHeadE i := by
  let g:=i38CubicA
  let p:=i38CubicHeadDeck
  let F:=moment (rearHead g (1:I38ResidueCubic))
  let w : List (Option (Pair I38ResidueCubic)):=[some (p 3),some (p 4),some (p 5)]
  simp only [historicalOrdinaryE,historical_front_word_backwards,historicalOrdinaryMarks,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  change g*(ordinaryPair p i).z*readTerminal g
    (some (p (firstMark i))::some (p (secondMark i))::w) F 0=_
  rw [i38_read_terminal_two_front]
  have a : readTerminal g w F 0=i38CubicHeadSuffixE 0 := i38_cubic_head_suffix_e_read 0
  have b : readTerminal g w F 1=i38CubicHeadSuffixE 1 := i38_cubic_head_suffix_e_read 1
  have c : readTerminal g w F 2=i38CubicHeadSuffixE 2 := i38_cubic_head_suffix_e_read 2
  rw [a,b,c]
  fin_cases i <;> decide

theorem i38_cubic_head_o_checked (i : Fin 3) :
    historicalOrdinaryO i38CubicA (1:I38ResidueCubic) i38CubicHeadDeck i=i38CubicHeadO i := by
  let g:=i38CubicA
  let p:=i38CubicHeadDeck
  let F:=moment (rearHead g (1:I38ResidueCubic))
  let w : List (Option (Pair I38ResidueCubic)):=[some (p 3),some (p 4),none]
  simp only [historicalOrdinaryO,historical_front_word_backwards,historicalOrdinaryMarks,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  change ((ordinaryPair p i).x*(p 5).z-(ordinaryPair p i).z*(p 5).x)*readTerminal g
    (some (p (firstMark i))::some (p (secondMark i))::w) F 0=_
  rw [i38_read_terminal_two_front]
  have a : readTerminal g w F 0=i38CubicHeadSuffixO 0 := i38_cubic_head_suffix_o_read 0
  have b : readTerminal g w F 1=i38CubicHeadSuffixO 1 := i38_cubic_head_suffix_o_read 1
  have c : readTerminal g w F 2=i38CubicHeadSuffixO 2 := i38_cubic_head_suffix_o_read 2
  rw [a,b,c]
  fin_cases i <;> decide

theorem i38_cubic_head_factor_checked :
    i38CenterOneWordHeadFactor i38CubicA (559:I38ResidueCubic)
      (i38CubicHeadQ 0) (i38CubicHeadQ 1) i38CubicHeadE i38CubicHeadO=
        i38CubicPack i38ResidueReplayHead := by decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
