module

public import RKCert.ReviewedNative.SDIRK8NoFifthSixthDouble
public import RKCert.ReviewedNative.SDIRK8SingleFrontDegreeFortyTwo

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open IntegerPolyRootReplay FirstFeedCircuit ShiftedWords CubicReads GradedPathHeight GradedPathHeight.Profile
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- The earlier ordinary double in a singleton-first depth-seven profile
is at height four. Its second double is at five or six; neither alternative
is asserted to exist, and the double-first profiles are not touched. -/
theorem singleton_first_fourth_split (o : HasOrder 8 A b) (width : s+1≤10)
    (low : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ q,¬Steps (edgeMatrix A g) b 8 q) {j : Fin (s+1)} (head : (forwardProfile short).Alone 1 j) :
    eval d42 g=0 ∧ ∃ t : ℕ,(t=5 ∨ t=6) ∧ (forwardProfile short).SplitClock (nodes A) 4 ∧
    (forwardProfile short).SplitClock (nodes A) t ∧
    ∀ r,r<8 → (forwardProfile short).census r=occupants 4 t r := by
  classical
  let D:=forwardProfile short
  obtain ⟨m,e,lt,n1,sm,se,census⟩:=no_earliest_two o width low g nz hd short
  obtain ⟨_,⟨k,tk⟩,root⟩:=single_first_degree42 o width low g nz hd short head
  have lm : m.val<e.val:=lt
  have em:=e.isLt
  have incompatible {v : ℕ} {i : Fin (s+1)} (one : D.Alone v i) : ¬D.SplitClock (nodes A) v:=by
    rintro ⟨a,b0,aa,la,ab,lb,ne⟩
    exact ne (congrArg (nodes A) ((one.2.2 a aa la).trans (one.2.2 b0 ab lb).symm))
  have n0 : m.val≠0:=by
    intro eq
    apply incompatible head
    simpa only [eq] using sm
  have n2 : m.val≠2:=by
    intro eq
    apply incompatible tk
    simpa only [eq] using sm
  have n4 : m.val≠4:=by
    intro eq
    have allS (v : Fin 5) : ∃ i,D.Alone v.val i:=by
      apply D.one_census
      have l:=v.isLt
      rw [census v.val (by omega)]
      simp [occupants,show v.val≠m.val+1 by omega,show v.val≠e.val+1 by omega]
    exact no_five_forward o width low g nz hd short (fun v=>(allS v).choose) (fun v=>(allS v).choose_spec)
  have main : m.val+1=4:=by omega
  refine ⟨root,e.val+1,by omega,?_,se,?_⟩
  · rwa [←main]
  · intro r hr
    simpa only [main] using census r hr

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
