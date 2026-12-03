module

public import RKCert.ReviewedNative.SDIRK8DepthSevenThreePairs
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticModel0
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticModel1
public import RKCert.ReviewedNative.SDIRK8OneTwoBezoutUnit

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay RKCert.Portable.SDIRK8DepthSevenRealDiagonals FiveAffineQuintic GradedPathHeight GradedPathHeight.Profile ShiftedWords FrontRead
variable {K : Type*} [Field K] [CharZero K]

variable {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

theorem no_double_one_two (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) : False := by
  let B:=nodes A k*nodes A l
  have rt:=(true_five_local_bank o w low nz hd tail sing).1
  have paid:=first_two_cleared_squares o w low nz hd short src one dOne two dTwo tail sing
  exact no_common_square_root g B rt ((true_quintic0 g B rt).symm.trans (paid 0 (by decide)))
    ((true_quintic1 g B rt).symm.trans (paid 1 (by decide)))

/-- If no active eight-edge path exists, the second doubleton can occur only
at height five or six. This does not assert feasibility of either layout. -/
theorem last_two_doubled_pairs (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    ∃ k : ℕ,(k=5 ∨ k=6) ∧ (forwardProfile short).SplitClock (nodes A) 1 ∧
      (forwardProfile short).SplitClock (nodes A) k ∧
      ∀ r,r<8 → (forwardProfile short).census r=occupants 1 k r := by
  classical
  let D:=forwardProfile short
  obtain ⟨k,loc,_,first,other,count⟩:=three_doubled_pairs o w low g nz hd short
  have ne : k≠2:=by
    rintro rfl
    obtain ⟨z,src⟩:=D.one_census (show D.census 0=1 by rw [count 0 (by decide)];decide)
    obtain ⟨u,v,h1,d1⟩:=pair_from_split (D:=D) (show D.census 1=2 by rw [count 1 (by decide)];decide) first
    obtain ⟨a,b',h2,d2⟩:=pair_from_split (D:=D) (show D.census 2=2 by rw [count 2 (by decide)];decide) other
    have alone (i : Fin 5) : ∃ j,D.Alone (7-i.val) j:=by
      apply D.one_census
      rw [count _ (by omega)]
      simp only [occupants,ite_eq_right (by omega : 7-i.val≠1),ite_eq_right (by omega : 7-i.val≠2)]
    choose tail sing using alone
    exact no_double_one_two o w low nz hd short src h1 d1 h2 d2 tail sing
  exact ⟨k,by omega,first,other,count⟩

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
