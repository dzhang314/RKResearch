module

public import RKCert.ReviewedNative.SDIRK8BilateralCover

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Bilateral
open GradedPathHeight GradedPathHeight.Profile ShiftedWords RearRead FiveFortyTwo.Squared

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

/-- The common rising cover need not be the true height function. Its
first three levels, however, agree with true incoming heights: the
height census leaves no earlier slot for the next carrier. -/
theorem Frame.true_opening (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    (forwardProfile short).Alone 0 F.z ∧ (forwardProfile short).PairAt 1 F.u F.v ∧
      (forwardProfile short).Alone 2 F.two := by
  classical
  let D:=forwardProfile short
  have all:=cover_full o w lo ng hd D
  have dom (j) : D.level j≤F.D.level j:=F.D.arrival_level (cover_full o w lo ng hd F.D j) (incoming_attained 7 j)
  obtain ⟨k,whereK,_,_,count⟩:=last_two_doubled_pairs o w lo g ng hd short
  have small (j) (lt : j≤2) : D.census j=if j=1 then 2 else 1:=by
    rw [count j (by omega)]
    have off : j≠k:=by omega
    by_cases eq : j=1
    · subst j
      simp [occupants,off]
    · simp [occupants,eq,off]
  obtain ⟨src,one⟩:=D.one_census (show D.census 0=1 by rw [small 0 (by decide)]; decide)
  have dz : D.level F.z=0:=by have v:=dom F.z;have p:=F.source.2.1;omega
  have srcZ : D.Alone 0 F.z:=(one.2.2 _ (all _) dz) ▸ one
  have at1 {i : Fin (s+1)} (level : F.D.level i=1) : D.level i=1:=by
    have limit:=dom i
    by_contra bad
    have eq:=srcZ.2.2 i (all i) (by omega)
    have zz:=F.source.2.1
    rw [eq] at level
    omega
  have h1:=at1 F.first.left.2
  have h2:=at1 F.first.right.2
  have both : D.PairAt 1 F.u F.v:=⟨F.first.ne,⟨all _,h1⟩,⟨all _,h2⟩,
    fun _=>D.two_census_cover (by rw [small 1 (by decide)]; decide) F.first.ne (all _) h1 (all _) h2⟩
  have ori:=F.at2.2.1
  have low:=dom F.two
  have d2 : D.level F.two=2:=by
    by_contra bad
    have cases : D.level F.two=0 ∨ D.level F.two=1:=by omega
    rcases cases with z|h
    · have eq:=srcZ.2.2 _ (all _) z
      rw [eq,F.source.2.1] at ori
      contradiction
    · rcases both.cover _ (all _) h with a|a
      · rw [a,F.first.left.2] at ori
        contradiction
      · rw [a,F.first.right.2] at ori
        contradiction
  obtain ⟨t,sing⟩:=D.one_census (show D.census 2=1 by rw [small 2 (by decide)];decide)
  exact ⟨srcZ,both,(sing.2.2 _ (all _) d2) ▸ sing⟩

end RKResearch.Certified.Graded.IntegralWord.Bilateral
