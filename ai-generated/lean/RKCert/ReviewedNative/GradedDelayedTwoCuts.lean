module

public import RKCert.ReviewedNative.GradedSingletonWedges
public import RKCert.ReviewedNative.GradedSingletonWordCovariance
public import RKCert.ReviewedNative.GradedIntegralWord

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed
open GradedPathHeight GradedPathHeight.Decorations GradedPathHeight.Wedges ShiftedWords
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def run3 : List (Option K):=[none,none,none]
def run4 : List (Option K):=[none,none,none,none]
def from2 (x : K) : List (Option K):=[none,none,some x]
def from5 (y : K) : List (Option K):=[some y,none,none]
def insert {R : Type*} [Zero R] (b : Bool) : List (Option R):=if b then [some 0] else []
def middle (b : Bool) (c : I→K) : I→K:=if b then c else 1

/-- Three genuine readings per term, with degree-six or degree-seven
middle word. The calibrating seven-hop scalar is multiplied, never divided. -/
def delayed (V : List (Option K)→K) (x y : K) (m : Bool) : K:=
  form (V (run3++run4)) (V (from2 x++run4)) (V (run4++run3)) (V (run4++from5 y))
    (V ((from2 x++insert m)++from5 y)) (V ((run3++insert m)++from5 y))
    (V ((from2 x++insert m)++run3)) (V ((run3++insert m)++run3))

theorem cross_read (N : Matrix I I K) (c b : I→K) (u v : List (Option K)) :
    Decorations.read N c b (u++v)=covector N c v b ⬝ᵥ column N c u 1 := by
  rw [Decorations.read,column_append,adjunction]

theorem middle_read (N : Matrix I I K) (c b : I→K) (u v : List (Option K)) (m : Bool) :
    Decorations.read N c b ((u++insert m)++v)=pair (middle m c) (covector N c v b) (column N c u 1) := by
  rw [cross_read,column_append]
  cases m
  · simp [insert,middle,column,pair]
  · change covector N c v b ⬝ᵥ (fun i=>(c i-0)*column N c u 1 i)=_
    simp only [sub_zero,middle,ite_true,pair]

/-- At four consecutive singleton cuts, a column and original covector
both delayed by one additional slot have disjoint supports. -/
theorem physical_delayed {N : Matrix I I K} {b : I→K} (D : Profile N b 7) (c : I→K)
    {i j k l : I} (two : D.Alone 2 i) (three : D.Alone 3 j) (four : D.Alone 4 k)
    (five : D.Alone 5 l) (m : Bool) : delayed (Decorations.read N c b) (c i) (c l) m=0 := by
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
  have e:=skew_zero D three four w a b2 u v z (middle m c)
  unfold delayed
  rw [middle_read,middle_read,middle_read,middle_read,cross_read,cross_read,cross_read,cross_read]
  exact e

def scalar (g : K) (w : List (Option K)) : K:=flow g (w.map affine) 0

variable [CharZero K] {A : Matrix I I K} {b : I→K}

theorem paid (o : HasOrder 8 A b) (g : K) (w : List (Option K)) (budget : w.length≤7) :
    scalar g w=40320*Decorations.read (edgeMatrix A g) (nodes A) b w := by
  have q:=actual_co o g w [] (by simp; omega)
  simp only [co,List.append_nil] at q
  rw [scalar,flow_pays g w 0 (by simpa only [Nat.zero_add] using budget),q]
  rfl

omit [CharZero K] in
theorem scale_delayed (U V : List (Option K)→K) (s x y : K) (m : Bool)
    (h : ∀ w,w.length≤7 → U w=s*V w) : delayed U x y m=s^3*delayed V x y m := by
  have mid : (insert (R:=K) m).length≤1:=by cases m <;> simp [insert]
  have lenF : (from2 x).length=3:=rfl
  have lenR : (from5 y).length=3:=rfl
  have l3 : (run3 (K:=K)).length=3:=rfl
  have l4 : (run4 (K:=K)).length=4:=rfl
  unfold delayed
  rw [h _ (by simp [List.length_append,l3,l4]),h _ (by simp [List.length_append,lenF,l4]),
    h _ (by simp [List.length_append,l4,l3]),h _ (by simp [List.length_append,l4,lenR]),
    h _ (by simp only [List.length_append,lenF,lenR];omega),h _ (by simp only [List.length_append,l3,lenR];omega),
    h _ (by simp only [List.length_append,lenF,l3];omega),h _ (by simp only [List.length_append,l3];omega)]
  unfold form
  ring

theorem two_original_delays (o : HasOrder 8 A b) (g : K) (D : Profile (edgeMatrix A g) b 7)
    {i j k l : I} (two : D.Alone 2 i) (three : D.Alone 3 j) (four : D.Alone 4 k)
    (five : D.Alone 5 l) (m : Bool) : delayed (scalar g) (nodes A i) (nodes A l) m=0 := by
  rw [scale_delayed _ _ (40320:K) _ _ m (paid o g),physical_delayed D _ two three four five,mul_zero]

end RKResearch.Certified.Graded.IntegralWord.Delayed
