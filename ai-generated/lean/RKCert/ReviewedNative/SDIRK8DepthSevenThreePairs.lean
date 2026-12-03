module

public import RKCert.ReviewedNative.SDIRK8ReflectedSuffixGates
public import RKCert.ReviewedNative.SDIRK8NoFirstThirdDouble

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords GradedPathHeight GradedPathHeight.Profile IntegerPolyRootReplay
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- Only the three stated original doubleton pairs survive this
native dispatch, with the degree-42 diagonal guard on the first. -/
theorem three_doubled_pairs (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ j,A j j=g) (short : ∀ j,¬Steps (edgeMatrix A g) b 8 j) :
    ∃ k : ℕ,(k=2 ∨ k=5 ∨ k=6) ∧ (k=2 → eval d42 g=0) ∧ (forwardProfile short).SplitClock (nodes A) 1 ∧
      (forwardProfile short).SplitClock (nodes A) k ∧
      ∀ r,r<8 → (forwardProfile short).census r=occupants 1 k r := by
  let D:=forwardProfile short
  obtain ⟨k,loc,first,other,count⟩:=first_split_other_four o width low g nz hd short
  have atOne (j : ℕ) (bound : j<8) (nj : j≠1) (nk : j≠k) : ∃ a,D.Alone j a:=by
    apply D.one_census
    rw [count j bound]
    simp only [occupants,ite_eq_right nj,ite_eq_right nk]
  have not4 : k≠4:=by
    intro h
    obtain ⟨i,si⟩:=atOne 2 (by decide) (by decide) (by omega)
    obtain ⟨j,sj⟩:=atOne 3 (by decide) (by decide) (by omega)
    obtain ⟨f,sf⟩:=atOne 5 (by decide) (by decide) (by omega)
    obtain ⟨u,su⟩:=atOne 6 (by decide) (by decide) (by omega)
    obtain ⟨z,sz⟩:=atOne 7 (by decide) (by decide) (by omega)
    exact no_reflected_1245 o width low nz hd si sj sf su sz
  refine ⟨k,by omega,?_,first,other,count⟩
  intro h
  obtain ⟨i,si⟩:=atOne 3 (by decide) (by decide) (by omega)
  obtain ⟨j,sj⟩:=atOne 4 (by decide) (by decide) (by omega)
  obtain ⟨f,sf⟩:=atOne 5 (by decide) (by decide) (by omega)
  obtain ⟨u,su⟩:=atOne 6 (by decide) (by decide) (by omega)
  obtain ⟨z,sz⟩:=atOne 7 (by decide) (by decide) (by omega)
  exact (reflected_1234_fit o width low nz hd si sj sf su sz).1

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
