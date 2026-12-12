module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueHeadTailData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38HeadPrefixQuadratic
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCubicModel
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Two marked terminal suffixes of length two, then one
named slot-three step. Four and three slots per branch,
never a decision on the expanded five-step word. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord

local instance : Fact (1<1031) := ⟨by decide⟩

def i38CubicHeadDeck (i : Fin 6) : Pair I38ResidueCubic :=
  let p:=i38ResidueReplayDeck.getD i.val []
  ⟨i38CubicPack (p.getD 0 (0,0,0)),i38CubicPack (p.getD 1 (0,0,0))⟩

def i38CubicHeadTailE (j : ℕ) : I38ResidueCubic :=
  i38CubicPack (i38ResidueHeadTailE.getD j (0,0,0))

def i38CubicHeadSuffixE (j : ℕ) : I38ResidueCubic :=
  i38CubicPack (i38ResidueHeadSuffixE.getD j (0,0,0))

def i38CubicHeadTailO (j : ℕ) : I38ResidueCubic :=
  i38CubicPack (i38ResidueHeadTailO.getD j (0,0,0))

def i38CubicHeadSuffixO (j : ℕ) : I38ResidueCubic :=
  i38CubicPack (i38ResidueHeadSuffixO.getD j (0,0,0))

theorem i38_cubic_head_tail_e_read (j : Fin 4) :
    readTerminal i38CubicA [some (i38CubicHeadDeck 4),some (i38CubicHeadDeck 5)]
      (moment (rearHead i38CubicA (1:I38ResidueCubic))) j.val=i38CubicHeadTailE j.val := by
  have base : moment (rearHead i38CubicA (1:I38ResidueCubic))=
      fun j=>2*i38CubicA*(mass (j+2):I38ResidueCubic) :=
    funext (i38_head_center_one_moment i38CubicA)
  rw [base]
  fin_cases j <;> decide

theorem i38_cubic_head_suffix_e_read (j : Fin 3) :
    readTerminal i38CubicA [some (i38CubicHeadDeck 3),some (i38CubicHeadDeck 4),some (i38CubicHeadDeck 5)]
      (moment (rearHead i38CubicA (1:I38ResidueCubic))) j.val=i38CubicHeadSuffixE j.val := by
  let F:=moment (rearHead i38CubicA (1:I38ResidueCubic))
  let w : List (Option (Pair I38ResidueCubic)):=[some (i38CubicHeadDeck 4),some (i38CubicHeadDeck 5)]
  have t₀ : readTerminal i38CubicA w F j.val=i38CubicHeadTailE j.val :=
    i38_cubic_head_tail_e_read ⟨j.val,lt_trans j.isLt (by decide : 3<4)⟩
  have t₁ : readTerminal i38CubicA w F (j.val+1)=i38CubicHeadTailE (j.val+1) :=
    i38_cubic_head_tail_e_read ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
  change ((j.val+1:ℕ):I38ResidueCubic)*(i38CubicHeadDeck 3).z*
      readTerminal i38CubicA w F (j.val+1)-(i38CubicHeadDeck 3).x*
      readTerminal i38CubicA w F j.val=_
  rw [t₀,t₁]
  fin_cases j <;> decide

theorem i38_cubic_head_tail_o_read (j : Fin 4) :
    readTerminal i38CubicA [some (i38CubicHeadDeck 4),none]
      (moment (rearHead i38CubicA (1:I38ResidueCubic))) j.val=i38CubicHeadTailO j.val := by
  have base : moment (rearHead i38CubicA (1:I38ResidueCubic))=
      fun j=>2*i38CubicA*(mass (j+2):I38ResidueCubic) :=
    funext (i38_head_center_one_moment i38CubicA)
  rw [base]
  fin_cases j <;> decide

theorem i38_cubic_head_suffix_o_read (j : Fin 3) :
    readTerminal i38CubicA [some (i38CubicHeadDeck 3),some (i38CubicHeadDeck 4),none]
      (moment (rearHead i38CubicA (1:I38ResidueCubic))) j.val=i38CubicHeadSuffixO j.val := by
  let F:=moment (rearHead i38CubicA (1:I38ResidueCubic))
  let w : List (Option (Pair I38ResidueCubic)):=[some (i38CubicHeadDeck 4),none]
  have t₀ : readTerminal i38CubicA w F j.val=i38CubicHeadTailO j.val :=
    i38_cubic_head_tail_o_read ⟨j.val,lt_trans j.isLt (by decide : 3<4)⟩
  have t₁ : readTerminal i38CubicA w F (j.val+1)=i38CubicHeadTailO (j.val+1) :=
    i38_cubic_head_tail_o_read ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
  change ((j.val+1:ℕ):I38ResidueCubic)*(i38CubicHeadDeck 3).z*
      readTerminal i38CubicA w F (j.val+1)-(i38CubicHeadDeck 3).x*
      readTerminal i38CubicA w F j.val=_
  rw [t₀,t₁]
  fin_cases j <;> decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
