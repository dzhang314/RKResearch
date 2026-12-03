module

public import RKCert.ReviewedNative.SDIRK8FortyTwoFitClocks
public import RKCert.ReviewedNative.SDIRK8FortyTwoSquareValue
public import RKCert.ReviewedNative.SDIRK8FiveSingletonSquare
public import RKCert.ReviewedNative.SDIRK8FirstGate1234
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open IntegerPolyRootReplay FiveSiteCardinal FirstFeedCircuit ShiftedWords CubicReads GradedPathHeight
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- The first true feed and second-height clock need not be proved again
if a later application retimes only other levels. -/
theorem cover_obstruction (o : HasOrder 8 A b) (g : K) (nz : g≠0) (tall : L g≠0)
    (D : Profile (edgeMatrix A g) b 7) (u : Fin 5→Fin (s+1)) (sing : ∀ j,D.Alone j.val (u j))
    (twice : nodes A (u 2)-g=2*(nodes A (u 1)-g)) (feed : liveCubic g (nodes A (u 1))=0) : False := by
  let c:=fun i=>nodes A (u i)
  have rows:=five_rows_at_cuts o g D (by decide : 1<2) (by decide : 2<3) (by decide : 3<4)
    (sing 1) (sing 2) (sing 3) (sing 4)
  have rt:=heightGate1234 g _ _ _ _ nz tall rows feed
  obtain ⟨p,q,r⟩:=fit_clocks g _ _ _ _ rt rows feed
  have c0:= (FivePrefix.first_two_reads g D u sing).1
  have c2 : c 2=2*c 1-g:=by
    change nodes A (u 2)=2*nodes A (u 1)-g
    linear_combination twice
  have allC (i : Fin 5) : (carrierScale:K)*c i=eval (clockNum i) g:=by
    have cases : ∀ k : Fin 5,k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4:=by decide
    rcases cases i with rfl|rfl|rfl|rfl|rfl
    · change (carrierScale:K)*nodes A (u 0)=_
      rw [c0,node0_read]
    · exact p
    · rw [node2_read g (c 1) p,c2]
    · exact q
    · exact r
  exact original_square_nonzero g c rt allC (FivePrefix.physical_square o g D u sing)

/-- Literal depth-seven layout with the only doubled levels at 5 and 6
is impossible: indeed the five initial forward levels cannot all be
singletons. No output-support, sign or distinct-clock assumption. -/
theorem no_five_forward (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ j,¬Steps (edgeMatrix A g) b 8 j)
    (u : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone j.val (u j)) : False := by
  have tall : L g≠0:=by
    intro z
    obtain ⟨i,steps⟩:=eight_at_tall_root o (by simpa only [Fintype.card_fin] using width) g z
    exact short i steps
  apply cover_obstruction o g nz tall (forwardProfile short) u sing
  · exact second_clock_twice o width low g nz hd short (sing 0) (sing 1) (sing 2).1 (sing 2).2.1
  · exact first_feed_model o width low g nz hd short (sing 0) (sing 1) (sing 2)

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
