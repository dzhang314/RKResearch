module

public import RKCert.ReviewedNative.GradedPathHeightSparseDonors
public import RKCert.ReviewedNative.GradedPathHeightMarkedWords

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
open Words
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {N : Matrix I I K} {b c : I→K} (D : Profile N b 7)

/-- The same original scalar receiver pays the head tap in the tall and
single-mark words. Both columns can vanish outside the marked site;
no scalar, tap or value of the output weight is divided out. -/
theorem first_feed_moment {j i : I} (head : D.Alone 1 j) (next : D.Alone 2 i) (g : K)
    (clocks : ∀ k,c k-g=(fw N 1 (1:I→K)) k) (twice : c i-g=2*(c j-g)) :
    N i j*oneRead N c b 1 (c j)=2*(c j-g)*(b ⬝ᵥ fw N 7 1) := by
  let h:=fw N 1 (1:I→K)
  have HC : D.Col 1 h:=D.col_power (D.all_col 1) 1
  have HT : D.Col 2 (fw N 2 1):=D.col_power (D.all_col 1) 2
  have HW : D.Col 2 (Words.diag c (c j) h):=D.mark_col HC (fun k a l=>by
    rw [head.2.2 k a l,sub_self])
  have HR : D.Row 2 (bw N 5 b):=D.row_power D.true_row
  have hNi := D.next_site_read head next.1 next.2.1 HC
  have hi : fw N 2 1 i=N i j*h j:=by
    rw [←fw_fw N 1 1]
    simpa only [fw,pow_one,h] using hNi
  have y :  c i-c j=c j-g:=by linear_combination twice
  change N i j*(b ⬝ᵥ fw N 5 (Words.diag c (c j) h))=_
  rw [show b ⬝ᵥ fw N 5 (Words.diag c (c j) h)=bw N 5 b ⬝ᵥ (Words.diag c (c j) h) from
    Matrix.dotProduct_mulVec _ _ _,pop N b 1 (m:=5) (n:=2) (t:=7) (by decide),
    D.singleton_dot next HR HW,D.singleton_dot next HR HT,hi]
  change N i j*(bw N 5 b i*((c i-c j)*h i))=2*(c j-g)*(bw N 5 b i*(N i j*h j))
  have clock (k : I) : h k=c k-g:=(clocks k).symm
  rw [clock i,clock j,twice,y]
  ring

end RKResearch.Certified.GradedPathHeight.Profile
