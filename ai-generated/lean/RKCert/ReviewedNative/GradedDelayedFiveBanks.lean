module

public import RKCert.ReviewedNative.GradedDelayedTwoCuts

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed
open GradedPathHeight GradedPathHeight.Decorations GradedPathHeight.Wedges ShiftedWords
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def leftBank (N : Matrix I I K) (c b : I→K) (y : K) : I→K:=
  rowWedge (covector N c (from5 y) b) (covector N c run3 b) (column N c run4 1)
def rightBank (N : Matrix I I K) (c b : I→K) (x : K) : I→K:=
  columnWedge (covector N c run4 b) (column N c (from2 x) 1) (column N c run3 1)

/-- Each of the two original delayed functionals has its own support
before the disjoint pairing. Neither seven-hop calibration is divided. -/
theorem delayed_banks {N : Matrix I I K} {b : I→K} (D : Profile N b 7) (c : I→K)
    {i j k l : I} (two : D.Alone 2 i) (three : D.Alone 3 j) (four : D.Alone 4 k)
    (five : D.Alone 5 l) : D.Row 3 (leftBank N c b (c l)) ∧ D.Col 4 (rightBank N c b (c i)) := by
  have all : D.Col 0 (1:I→K):=D.all_col 1
  have a : D.Col 3 (column N c (from2 (c i)) 1):=col_scan D c (from2 (c i)) (r:=0)
    ⟨True.intro,True.intro,(fun p ap h=>congrArg c (two.2.2 p ap h)),True.intro⟩ all
  have b2 : D.Col 3 (column N c run3 1):=col_scan D c run3 (r:=0)
    ⟨True.intro,True.intro,True.intro,True.intro⟩ all
  have z : D.Col 4 (column N c run4 1):=col_scan D c run4 (r:=0)
    ⟨True.intro,True.intro,True.intro,True.intro,True.intro⟩ all
  have w : D.Row 3 (covector N c run4 b):=row_scan D c run4 (r:=3)
    ⟨True.intro,True.intro,True.intro,True.intro,True.intro⟩ D.true_row
  have u : D.Row 4 (covector N c (from5 (c l)) b):=row_scan D c (from5 (c l)) (r:=4)
    ⟨(fun p ap h=>congrArg c (five.2.2 p ap h)),True.intro,True.intro,True.intro⟩ D.true_row
  have v : D.Row 4 (covector N c run3 b):=row_scan D c run3 (r:=4)
    ⟨True.intro,True.intro,True.intro,True.intro⟩ D.true_row
  exact ⟨row_pass D four u v z,column_pass D three w a b2⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed
