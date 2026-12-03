module

public import RKCert.ReviewedNative.SDIRK8SignedTwinGraph
public import RKCert.ReviewedNative.SDIRK8NoFifthSixthDouble
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords GradedPathHeight GradedPathHeight.Profile RearRead FirstFeedCircuit CubicReads
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

/-- Once a member of the height-four pair has no edge into the
singleton at five, raising that member creates a five-singleton cover.
All first and second feed information comes from the unchanged head. -/
theorem raise_four_contradiction (o : HasOrder 8 A b) (nz : g≠0) (tall : L g≠0)
    (front : Fin 4→Fin (s+1)) (ones : ∀ j,D.Alone j.val (front j))
    (twice : nodes A (front 2)-g=2*(nodes A (front 1)-g)) (feed : liveCubic g (nodes A (front 1))=0)
    {i j k : Fin (s+1)} (pair : D.PairAt 4 i j) (five : D.Alone 5 k) (absent : edgeMatrix A g k i=0) : False := by
  have gap (x) (ax : D.active x) (e : edgeMatrix A g x i≠0) : D.level x≠4+1 :=
    fun h=>e ((congrArg (fun y=>edgeMatrix A g y i) (five.2.2 x ax h)).trans absent)
  let E:=D.raiseOne i 4 pair.left.2 (by decide) gap
  let a : Fin 5→Fin (s+1):=![front 0,front 1,front 2,front 3,j]
  have one (n : Fin 5) : E.Alone n.val (a n):=by
    fin_cases n
    · exact D.raised_lower (by decide : 0<4) (ones 0)
    · exact D.raised_lower (by decide : 1<4) (ones 1)
    · exact D.raised_lower (by decide : 2<4) (ones 2)
    · exact D.raised_lower (by decide : 3<4) (ones 3)
    · exact D.raised_remaining pair.ne.symm pair.right.1 pair.right.2 pair.cover
  exact cover_obstruction o g nz tall E a one twice feed

theorem no_four_six_cover (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ l,A l l=g) (tall : L g≠0)
    (front : Fin 4→Fin (s+1)) (ones : ∀ j,D.Alone j.val (front j))
    (twice : nodes A (front 2)-g=2*(nodes A (front 1)-g)) (feed : liveCubic g (nodes A (front 1))=0)
    {x y z u v k : Fin (s+1)} (P : D.PairAt 4 x y) (different : nodes A x≠nodes A y)
    (five : D.Alone 5 k) (six : D.PairAt 6 u v) (seven : D.Alone 7 z) : False := by
  obtain ⟨lo,w⟩:=seven_always o (by simpa only [Fintype.card_fin] using width) g
  by_cases ex : edgeMatrix A g k x=0
  · exact raise_four_contradiction o nz tall front ones twice feed P five ex
  by_cases ey : edgeMatrix A g k y=0
  · exact raise_four_contradiction o nz tall front ones twice feed P.flip five ey
  have rx:=fourth_feed_clock o width low nz hd w seven six five P.left.2 ex
  have ry:=fourth_feed_clock o width low nz hd w seven six five P.right.2 ey
  apply different
  unfold rearShift at rx ry
  linear_combination (ry-rx)/2

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
