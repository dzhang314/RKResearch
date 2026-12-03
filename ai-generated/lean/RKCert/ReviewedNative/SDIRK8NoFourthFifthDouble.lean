module

public import RKCert.ReviewedNative.SDIRK8NoFourthSixthDouble
public import RKCert.ReviewedNative.SDIRK8SignedSingleFeed

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords GradedPathHeight GradedPathHeight.Profile RearRead FirstFeedCircuit CubicReads
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

theorem no_four_five_cover (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ l,A l l=g) (tall : L g≠0)
    (front : Fin 4→Fin (s+1)) (ones : ∀ j,D.Alone j.val (front j))
    (twice : nodes A (front 2)-g=2*(nodes A (front 1)-g)) (feed : liveCubic g (nodes A (front 1))=0)
    {x y z i j u : Fin (s+1)} (P : D.PairAt 4 x y) (different : nodes A x≠nodes A y)
    (five : D.PairAt 5 i j) (split : nodes A i≠nodes A j) (six : D.Alone 6 u) (seven : D.Alone 7 z) : False := by
  have retime {l k : Fin (s+1)} (pair : D.PairAt 5 l k) (absent : edgeMatrix A g u l=0) : False:=by
    have gap (a) (ha : D.active a) (tap : edgeMatrix A g a l≠0) : D.level a≠5+1 :=
      fun h=>tap ((congrArg (fun v=>edgeMatrix A g v l) (six.2.2 a ha h)).trans absent)
    let E:=D.raiseOne l 5 pair.left.2 (by decide) gap
    have o4 : E.PairAt 4 x y:=P.raise_lower (by decide)
    have o5 : E.Alone 5 k:=D.raised_remaining pair.ne.symm pair.right.1 pair.right.2 pair.cover
    have o6 : E.PairAt 6 l u:=pair.raise_joins six (by decide) gap
    have o7 : E.Alone 7 z:=seven.raise_other (by decide) (by decide)
    have heads (n : Fin 4) : E.Alone n.val (front n):=D.raised_lower (by have t:=n.isLt;omega) (ones n)
    exact no_four_six_cover o width low nz hd tall front heads twice feed o4 different o5 o6 o7
  by_cases ei : edgeMatrix A g u i=0
  · exact retime five ei
  by_cases ej : edgeMatrix A g u j=0
  · exact retime five.flip ej
  have a:=fifth_feed_clock o width low nz hd seven six five.left.2 ei
  have d:=fifth_feed_clock o width low nz hd seven six five.right.2 ej
  apply split
  unfold rearShift at a d
  linear_combination d-a

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
