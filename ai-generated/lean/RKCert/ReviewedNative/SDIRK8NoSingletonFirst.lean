module

public import RKCert.ReviewedNative.SDIRK8NoFourthFifthDouble
public import RKCert.ReviewedNative.SDIRK8SingleFrontFourthSplit

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords GradedPathHeight GradedPathHeight.Profile RearRead FirstFeedCircuit CubicReads

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- Under true ordinary order eight, a strict field tableau at width at
most ten must have a split first true height or an eight-edge live path.
There is no full-support, positivity or reverse-tableau order premise. -/
theorem no_singleton_first (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ q,¬Steps (edgeMatrix A g) b 8 q)
    {j : Fin (s+1)} (head : (forwardProfile short).Alone 1 j) : False := by
  let D:=forwardProfile short
  have tall : L g≠0:=by
    intro z
    obtain ⟨i,walk⟩:=eight_at_tall_root o (by simpa only [Fintype.card_fin] using width) g z
    exact short i walk
  obtain ⟨_,r,loc,sa,sr,counts⟩:=singleton_first_fourth_split o width low g nz hd short head
  have early (n : Fin 4) : ∃ i,D.Alone n.val i:=by
    apply D.one_census
    have bound:=n.isLt
    rw [counts n.val (by omega)]
    simp [occupants,show n.val≠4 by omega,show n.val≠r by omega]
  let a : Fin 4→Fin (s+1):=fun n=>(early n).choose
  have one (n : Fin 4) : D.Alone n.val (a n):=(early n).choose_spec
  have law:=second_clock_twice o width low g nz hd short (one 0) (one 1) (one 2).1 (one 2).2.1
  have cubic:=first_feed_model o width low g nz hd short (one 0) (one 1) (one 2)
  obtain ⟨x,y,P,dif⟩:=pair_from_split (D:=D) (show D.census 4=2 by
    rw [counts 4 (by decide)];simp [occupants,show 4≠r by omega]) sa
  obtain ⟨z,seven⟩:=D.one_census (show D.census 7=1 by
    rw [counts 7 (by decide)];simp [occupants,show 7≠r by omega])
  rcases loc with rfl|rfl
  · obtain ⟨i,k,others,dk⟩:=pair_from_split (D:=D) (show D.census 5=2 by
      rw [counts 5 (by decide)];decide) sr
    obtain ⟨u,six⟩:=D.one_census (show D.census 6=1 by rw [counts 6 (by decide)];decide)
    exact no_four_five_cover o width low nz hd tall a one law cubic P dif others dk six seven
  · obtain ⟨i,k,others,_⟩:=pair_from_split (D:=D) (show D.census 6=2 by
      rw [counts 6 (by decide)];decide) sr
    obtain ⟨u,five⟩:=D.one_census (show D.census 5=1 by rw [counts 5 (by decide)];decide)
    exact no_four_six_cover o width low nz hd tall a one law cubic P dif five others seven

/-- At exact depth seven the first genuine doubleton is now forced to
be height one. The other double is at height two, three, four, five,
or six; no such tableau is asserted to exist. -/
theorem first_height_split (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ q,¬Steps (edgeMatrix A g) b 8 q) :
    ∃ e : Fin 6,0<e.val ∧ (forwardProfile short).SplitClock (nodes A) 1 ∧
      (forwardProfile short).SplitClock (nodes A) (e.val+1) ∧
      ∀ r,r<8 → (forwardProfile short).census r=occupants 1 (e.val+1) r := by
  obtain ⟨m,e,lt,_,sm,se,counts⟩:=no_earliest_two o width low g nz hd short
  have m0 : m.val=0:=by
    by_contra bad
    have lm:m.val<e.val:=lt
    have one : (forwardProfile short).census 1=1:=by
      rw [counts 1 (by decide)]
      unfold occupants
      rw [ite_eq_right (show 1≠m.val+1 by omega),ite_eq_right (show 1≠e.val+1 by omega)]
    obtain ⟨j,h⟩:=(forwardProfile short).one_census one
    exact no_singleton_first o width low g nz hd short h
  refine ⟨e,by have t:m.val<e.val:=lt;omega,?_,se,?_⟩
  · simpa only [m0,Nat.zero_add] using sm
  · intro r lim
    simpa only [m0,Nat.zero_add] using counts r lim

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
